use crate::rc::{Dec, Enc};

const TBITS: u32 = 20;
const LIMIT: usize = 63;
const MRU: u32 = 20;

#[derive(Clone, Copy)]
#[repr(C)]
struct Slot {
    p: u16,
    n: u16,
}
const EVEN: Slot = Slot { p: 32768, n: 0 };

#[inline]
pub fn mx(a: u32, b: u32) -> u32 {
    (a.rotate_left(11) ^ b).wrapping_mul(0x9e37_79b1).wrapping_add(0x7f4a_7c15)
}

#[inline]
pub fn mask(n: u32) -> u32 {
    ((1u64 << (n & 63)) - 1) as u32
}

#[inline]
pub fn peek(b: &[u8], pos: usize, n: u32) -> u32 {
    let i = pos >> 3;
    let w = match b.get(i..i + 8) {
        Some(s) => u64::from_le_bytes(s.try_into().unwrap()),
        None => {
            let mut t = [0; 8];
            let s = b.get(i..).unwrap_or(&[]);
            t[..s.len()].copy_from_slice(s);
            u64::from_le_bytes(t)
        }
    };
    (w >> (pos & 7)) as u32 & mask(n)
}

#[inline]
fn poke(b: &mut [u8], pos: usize, n: u32, v: u32) {
    let (mut w, mut i, mut left) = ((v as u64) << (pos & 7), pos >> 3, n as i32 + (pos & 7) as i32);
    if let Some(s) = b.get_mut(i..i + 8) {
        s.copy_from_slice(&(u64::from_le_bytes((&*s).try_into().unwrap()) | w).to_le_bytes());
        return;
    }
    while left > 0 {
        b[i] |= w as u8;
        w >>= 8;
        i += 1;
        left -= 8;
    }
}

pub struct Codec<'a, const E: bool> {
    inp: &'a [u8],
    out: &'a mut [u8],
    pub pos: usize,
    pub limit: usize,
    pub over: bool,
    acc: u64,
    nacc: u32,
    wat: usize,
    t: Vec<Slot>,
    klast: Vec<u8>,
    pub wstat: Vec<[u32; 5]>,
    pub wbest: Vec<u8>,
    wsel: Vec<u8>,
    mru: Vec<u16>,
    rate: [i64; LIMIT + 1],
    pub kc: u32,
    pub lastk: u32,
    enc: Enc,
    dec: Dec<'a>,
    raw: Vec<u8>,
    rawsrc: &'a [u8],
    rawpos: usize,
    dry: bool,
}

impl<'a> Codec<'a, true> {
    pub fn enc(inp: &'a [u8]) -> Self {
        Self::new(inp, &mut [], &[], &[], false)
    }

    pub fn dry(inp: &'a [u8]) -> Self {
        Self::new(inp, &mut [], &[], &[], true)
    }

    pub fn finish(&mut self) -> (Vec<u8>, Vec<u8>) {
        self.raw.truncate(self.rawpos.div_ceil(8));
        (std::mem::replace(&mut self.enc, Enc::new()).finish(), std::mem::take(&mut self.raw))
    }
}

impl<'a> Codec<'a, false> {
    pub fn dec(rc: &'a [u8], raw: &'a [u8], out: &'a mut [u8]) -> Self {
        Self::new(&[], out, rc, raw, false)
    }
}

impl<'a, const E: bool> Codec<'a, E> {
    fn new(inp: &'a [u8], out: &'a mut [u8], rc: &'a [u8], rawsrc: &'a [u8], dry: bool) -> Self {
        let size = |n: usize| if dry { 0 } else { n };
        let r = |n: usize| (65536.0 / (n as f64 + 1.5)) as i64;
        Self {
            rate: std::array::from_fn(r),
            inp,
            out,
            pos: 0,
            limit: 0,
            over: false,
            acc: 0,
            nacc: 0,
            wat: 0,
            t: vec![EVEN; size(1 << TBITS)],
            kc: 0,
            lastk: 0,
            klast: vec![1; size(1 << 16)],
            wstat: vec![],
            wbest: vec![],
            wsel: vec![0xff; size(1 << 16)],
            mru: vec![0; size(1 << MRU)],
            enc: Enc::new(),
            dec: Dec::new(rc),
            raw: vec![],
            rawsrc,
            rawpos: 0,
            dry,
        }
    }

    #[inline]
    pub fn is_dry(&self) -> bool {
        E && self.dry
    }

    #[inline]
    fn skip(&mut self, n: usize, w: usize) {
        let k = n.min((self.limit.saturating_sub(self.pos)) / w);
        self.pos += k * w;
        self.over |= k < n;
    }

    pub fn output(&self) -> &[u8] {
        self.out
    }

    pub fn len(&self) -> usize {
        (if E { self.inp.len() } else { self.out.len() }) * 8
    }

    pub fn span(&self, at: usize, n: usize) -> &[u8] {
        let b = if E { self.inp } else { &*self.out };
        &b[at.min(b.len())..(at + n).min(b.len())]
    }

    #[inline]
    pub fn slot(&self, cx: u32) -> usize {
        (cx.wrapping_mul(0x9e37_79b1) >> (32 - TBITS)) as usize
    }

    #[inline]
    pub fn line(&self, cx: u32) -> usize {
        self.slot(cx) & !7
    }

    #[inline]
    pub fn bit(&mut self, cx: u32, b: u32) -> u32 {
        self.bit_at(self.slot(cx), b)
    }

    #[inline]
    pub fn bit_at(&mut self, at: usize, b: u32) -> u32 {
        if E && self.dry {
            return b;
        }
        let s = &mut self.t[at];
        let p = (s.p >> 4 | 1) as u32;
        let b = if E {
            self.enc.bit(p, b);
            b
        } else {
            self.dec.bit(p)
        };
        let t = if b != 0 { 65535 } else { 0 };
        s.p = (s.p as i64 + (((t - s.p as i64) * self.rate[s.n as usize & LIMIT]) >> 16)) as u16;
        s.n += (s.n < LIMIT as u16) as u16;
        b
    }

    #[inline]
    pub fn tree(&mut self, v: u32, n: u32, cx: u32) -> u32 {
        if E && self.dry {
            return v & mask(n);
        }
        let mi = (mx(cx, 0x5ee) >> (32 - MRU)) as usize;
        let pred = self.mru[mi] as u32;
        if n > 2 && self.bit(mx(cx, 0x5ef), (v & mask(n) == pred) as u32) != 0 {
            return pred;
        }
        let (mut x, mut left) = (1, n);
        while left > 0 {
            let (l, g, mut y) = (self.slot(mx(cx, x)) & !15, left.min(4), 1);
            for _ in 0..g {
                left -= 1;
                y = y << 1 | self.bit_at(l + y as usize, v >> left & 1);
            }
            x = x << g | y & mask(g);
        }
        self.mru[mi] = (x & mask(n)) as u16;
        x & mask(n)
    }

    #[inline(always)]
    fn ksym(&mut self, k: u32, max: u32, cx: u32, guess: u32) -> u32 {
        let (g, l) = (guess.min(max), self.slot(cx) & !15);
        if self.bit_at(l, (k == g) as u32) != 0 {
            return g;
        }
        let up = if g == 0 { 1 } else if g == max { 0 } else { self.bit_at(l + 1, (k > g) as u32) };
        let (lim, mut d) = (if up != 0 { max - g } else { g }, 1);
        let at = |d: u32| l + (if d <= 3 { 1 + d } else { 4 + d.min(6) } + 3 * up) as usize;
        while d < lim && self.bit_at(at(d), (k.abs_diff(g) > d) as u32) != 0 {
            d += 1;
        }
        if up != 0 { g + d } else { g - d }
    }

    #[inline(always)]
    pub fn direct(&mut self, v: u32, n: u32) -> u32 {
        if n == 0 {
            return 0;
        }
        let v = if E && self.dry {
            v & mask(n)
        } else if E {
            if self.raw.len() < self.rawpos / 8 + 16 {
                self.raw.resize(self.raw.len() * 2 + 1024, 0);
            }
            poke(&mut self.raw, self.rawpos, n, v & mask(n));
            v & mask(n)
        } else {
            peek(self.rawsrc, self.rawpos, n)
        };
        self.rawpos += n as usize;
        v
    }

    #[inline(always)]
    fn tail(&mut self, k: u32, neg: u32, mag: u32) -> u32 {
        if k == 0 {
            return 0;
        }
        let b = self.direct(neg << (k - 1) | mag & mask(k - 1), k);
        let x = 1 << (k - 1) | b & mask(k - 1);
        if b >> (k - 1) != 0 { x.wrapping_neg() } else { x }
    }

    pub fn num(&mut self, v: u32, n: u32, cx: u32, pred: u32) -> u32 {
        if n == 0 {
            return 0;
        }
        if E && self.dry {
            return v & mask(n);
        }
        let (m, pred) = (mask(n), pred & mask(n));
        if self.bit(cx, (v == pred) as u32) != 0 {
            return pred;
        }
        let d = v.wrapping_sub(pred) & m;
        let neg = d >> (n - 1) & 1;
        let mag = if neg != 0 { d.wrapping_neg() & m } else { d };
        let ki = (cx.wrapping_mul(0x9e37_79b1) >> 16) as usize;
        let guess = self.klast[ki] as u32;
        let k = self.ksym(32 - mag.leading_zeros(), n, mx(cx, 1), guess);
        self.klast[ki] = k as u8;
        pred.wrapping_add(self.tail(k, neg, mag)) & m
    }

    #[inline]
    pub fn room(&mut self, n: u32) -> bool {
        self.over |= self.pos + n as usize > self.limit;
        !self.over
    }

    #[inline]
    pub fn get(&self, n: u32) -> u32 {
        if E { peek(self.inp, self.pos, n) } else { 0 }
    }

    #[inline]
    pub fn put(&mut self, n: u32, v: u32) {
        if !E && n > 0 {
            self.acc |= ((v & mask(n)) as u64) << self.nacc;
            self.nacc += n;
            if self.nacc >= 32 {
                let s = &mut self.out[self.wat..self.wat + 4];
                s.copy_from_slice(&(u32::from_le_bytes((&*s).try_into().unwrap()) | self.acc as u32).to_le_bytes());
                (self.wat, self.acc, self.nacc) = (self.wat + 4, self.acc >> 32, self.nacc - 32);
            }
        }
        self.pos += n as usize;
    }

    pub fn sync(&mut self) {
        for k in 0..self.nacc.div_ceil(8) as usize {
            if let Some(b) = self.out.get_mut(self.wat + k) {
                *b |= (self.acc >> (8 * k)) as u8;
            }
        }
    }

    pub fn poke_at(&mut self, at: usize, n: u32, v: u32) {
        if !E && n > 0 {
            poke(self.out, at, n, v & mask(n));
        }
    }

    #[inline]
    pub fn look(&self, skip: u32, n: u32) -> u32 {
        let at = self.pos + skip as usize;
        if !E || at >= self.limit {
            return 0;
        }
        peek(self.inp, at, n) & mask((self.limit - at).min(32) as u32)
    }

    pub fn pnum(&mut self, v: u32, n: u32, cx: u32, s: &mut [u32; 8], alt: [u32; 3], ec: u32) -> u32 {
        if n == 0 {
            return 0;
        }
        if E && self.dry {
            return v & mask(n);
        }
        let (m, prev) = (mask(n), s[0] & mask(n));
        let l = self.line(mx(cx, ec));
        if self.bit_at(l + (s[3] >> 8 & 1) as usize, (v == prev) as u32) != 0 {
            s[3] |= 0x100;
            self.lastk = 0;
            return prev;
        }
        s[3] &= !0x100;
        let sm = |d: u32| if (d & m) >> (n - 1) != 0 { (1, d.wrapping_neg() & m) } else { (0, d & m) };
        let bl = |x: u32| 32 - x.leading_zeros();
        let (wi, alts) = ((cx.wrapping_mul(0x9e37_79b1) >> 16) as usize, [0, s[1], alt[0], alt[1], alt[2]]);
        if E && !self.wstat.is_empty() {
            let st = &mut self.wstat[wi];
            (0..5).for_each(|i| st[i] += bl(sm(v.wrapping_sub(prev.wrapping_add(alts[i]))).1));
        }
        let w = match self.wsel[wi] {
            0xff => {
                let w = self.tree(if E { self.wbest.get(wi).copied().unwrap_or(0) as u32 } else { 0 }, 3, mx(cx, 0x77a)).min(4);
                self.wsel[wi] = w as u8;
                w as usize
            }
            w => w as usize,
        };
        let base = prev.wrapping_add(alts[w]) & m;
        let (neg, mag) = sm(v.wrapping_sub(base));
        let (lk, lr, kc) = (bl(sm(s[1]).1), s[3] >> 16 & 63, self.kc);
        let kx = lk.div_ceil(3).min(3) | lr.min(15) << 2 | kc.min(7) << 6;
        let k = self.ksym(bl(mag), n, mx(mx(cx, 16), kx), lr);
        s[3] = s[3] & !0x3f_0000 | k << 16;
        self.lastk = k + 1;
        let x = self.tail(k, neg, mag);
        let v = base.wrapping_add(x) & m;
        (s[0], s[1]) = (v, v.wrapping_sub(prev) & m);
        v
    }

    #[inline]
    pub fn pval(&mut self, n: u32, cx: u32, s: &mut [u32; 8], alt: [u32; 3]) -> u32 {
        if !self.room(n) {
            return 0;
        }
        let v = self.pnum(self.get(n), n, cx, s, alt, 0);
        self.put(n, v);
        v
    }

    #[inline]
    pub fn val(&mut self, n: u32, cx: u32, pred: u32) -> u32 {
        if !self.room(n) {
            return 0;
        }
        let v = self.num(self.get(n), n, cx, pred);
        self.put(n, v);
        v
    }

    #[inline]
    pub fn sym(&mut self, n: u32, cx: u32) -> u32 {
        if !self.room(n) {
            return 0;
        }
        let v = self.tree(self.get(n), n, cx);
        self.put(n, v);
        v
    }

    #[inline]
    pub fn flag(&mut self, cx: u32) -> bool {
        if !self.room(1) {
            return false;
        }
        let v = self.bit(cx, self.get(1));
        self.put(1, v);
        v != 0
    }

    pub fn raw(&mut self, n: usize) {
        for at in (0..n).step_by(32) {
            let k = (n - at).min(32) as u32;
            if !self.room(k) {
                return;
            }
            let v = self.direct(self.get(k), k);
            self.put(k, v);
        }
    }

    pub fn fill(&mut self, n: usize, kind: u32) {
        if self.is_dry() {
            return self.skip(n, 1);
        }
        let mut h = 1u32;
        for _ in 0..n {
            if !self.room(1) {
                return;
            }
            let b = self.bit(mx(kind, h & 0xffff), self.get(1));
            self.put(1, b);
            h = h << 1 | b;
        }
    }

    pub fn bytes(&mut self, n: usize, kind: u32, text: bool) {
        if self.is_dry() {
            return self.skip(n, 8);
        }
        let (mut c1, mut c2) = (0, 0);
        for i in 0..n {
            if !self.room(8) {
                return;
            }
            let cx = if text { mx(mx(kind, c1), c2) } else { mx(mx(kind, i.min(47) as u32), c1) };
            (c2, c1) = (c1, self.sym(8, cx));
        }
    }

    pub fn cstr(&mut self, kind: u32) {
        let (mut c1, mut c2) = (0, 0);
        while self.room(8) {
            (c2, c1) = (c1, self.sym(8, mx(mx(kind, c1), c2)));
            if c1 == 0 {
                return;
            }
        }
    }
}
