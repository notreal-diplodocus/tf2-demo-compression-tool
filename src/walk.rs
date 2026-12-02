use crate::codec::{Codec, mask, mx};
use std::sync::Arc;
use crate::tables::{DPT_ARRAY, Dec, Fl, Plan, SPROP_LOWPRECISION, SPROP_NORMAL, Tables, log2, width};

const MAX_EDICTS: usize = 2048;
const NOCLASS: u16 = u16::MAX;
const UBV: [u32; 4] = [4, 8, 12, 32];

const fn k(i: u32) -> u32 {
    i.wrapping_mul(0x85eb_ca6b) ^ 0xc2b2_ae35
}

fn sel_of(d: u32) -> u32 {
    (d >= 16) as u32 + (d >= 256) as u32 + (d >= 4096) as u32
}

type Slot = [u32; 8];
type Cands = Vec<(u16, u8)>;

#[derive(Clone, Default)]
struct Ent {
    class: u16,
    serial: u32,
    was: u8,
    fresh: bool,
    mem: Vec<Slot>,
    t: u32,
    dtp: u32,
    pt: Vec<u32>,
    cands: Cands,
    ecands: Cands,
    last: Vec<u16>,
    rep: bool,
}

#[inline]
fn sgn(neg: u32, mag: u32, n: u32) -> u32 {
    (if neg != 0 { mag.wrapping_neg() } else { mag }) & mask(n)
}

#[inline]
fn unsgn(v: u32, n: u32) -> (u32, u32) {
    if v >> (n - 1) & 1 != 0 { (1, v.wrapping_neg() & mask(n)) } else { (0, v) }
}

const FRESH: u16 = 0x8000;

fn age(cands: &mut Cands, cur: &[u16], out: &mut Cands) {
    let news = |x: u16| (x >> 15) as u8;
    let (mut i, mut j) = (0, 0);
    while let Some(&(c, h)) = cands.get(i) {
        let x = cur.get(j).map_or(u16::MAX, |&x| x);
        let hit = x & !FRESH == c;
        let nh = h << 1 | (hit as u8 & news(x));
        if x & !FRESH < c || (nh == 0 && !hit) {
            break;
        }
        (cands[i].1, i, j) = (nh, i + 1, j + hit as usize);
    }
    if i == cands.len() && j >= cur.len() {
        return;
    }
    out.clear();
    out.extend_from_slice(&cands[..i]);
    for &(c, h) in &cands[i..] {
        while cur.get(j).is_some_and(|&x| x & !FRESH < c) {
            out.push((cur[j] & !FRESH, news(cur[j])));
            j += 1;
        }
        let hit = cur.get(j).filter(|&&x| x & !FRESH == c);
        j += hit.is_some() as usize;
        let nh = h << 1 | hit.map_or(0, |&x| news(x));
        if nh != 0 || hit.is_some() {
            out.push((c, nh));
        }
    }
    out.extend(cur[j.min(cur.len())..].iter().map(|&x| (x & !FRESH, news(x))));
    std::mem::swap(cands, out);
}

#[derive(Clone, Default)]
pub struct Shared {
    pub plans: Vec<Option<Arc<Plan>>>,
    hint: Vec<Option<u16>>,
    pub class_bits: u32,
    tabled: bool,
}

pub struct Walk<'a, const E: bool> {
    pub c: Codec<'a, E>,
    cmd: u32,
    tick: u32,
    info: [Slot; 19],
    seq: [u32; 3],
    len: [u32; 8],
    uc: [Slot; 14],
    mid: u32,
    ntick: [u32; 2],
    misc: [u32; 16],
    um_len: [u32; 256],
    class_bits: u32,
    pe: [u32; 4],
    tabled: bool,
    plans: Vec<Option<Arc<Plan>>>,
    ents: Vec<Ent>,
    cls: Vec<Ent>,
    te: Vec<Ent>,
    ecands: Cands,
    nlist: Vec<u16>,
    scratch: Vec<u16>,
    aged: Cands,
    sib: [[(u32, u32); 3]; 33],
    epoch: u32,
    snd: [u32; 2],
    sorg: Vec<[u32; 3]>,
    bail: bool,
    from: u32,
    hint: Vec<Option<u16>>,
    dts: [u32; 2],
    r: u32,
    chg: bool,
}

impl<'a, const E: bool> Walk<'a, E> {
    pub fn new(c: Codec<'a, E>) -> Self {
        Self {
            c,
            cmd: 0,
            tick: 0,
            info: [[0; 8]; 19],
            seq: [0; 3],
            len: [0; 8],
            uc: [[0; 8]; 14],
            mid: 0,
            ntick: [0; 2],
            misc: [0; 16],
            um_len: [0; 256],
            class_bits: 0,
            pe: [0; 4],
            tabled: false,
            plans: vec![],
            ents: vec![Ent { class: NOCLASS, ..Default::default() }; MAX_EDICTS],
            cls: vec![],
            te: vec![],
            ecands: vec![],
            nlist: vec![],
            scratch: vec![],
            aged: vec![],
            sib: [[(0, 0); 3]; 33],
            epoch: 0,
            snd: [0; 2],
            sorg: vec![[0; 3]; MAX_EDICTS],
            bail: false,
            from: 0,
            hint: vec![],
            dts: [0; 2],
            r: 0,
            chg: false,
        }
    }

    fn open(&mut self, n: usize) -> (usize, usize) {
        let old = self.c.limit;
        self.c.limit = (self.c.pos + n).min(old);
        (self.c.limit, old)
    }

    fn close(&mut self, (end, old): (usize, usize), kind: u32) {
        (self.c.over, self.bail) = (false, false);
        self.c.fill(end - self.c.pos, kind);
        self.c.limit = old;
    }

    fn len(&mut self, i: usize) -> usize {
        self.len[i] = self.c.val(32, k(10 + i as u32), self.len[i]);
        self.len[i] as usize
    }

    pub fn shared(&self) -> Shared {
        Shared { plans: self.plans.clone(), hint: self.hint.clone(), class_bits: self.class_bits, tabled: self.tabled }
    }

    pub fn classes(&self) -> Vec<u16> {
        self.ents.iter().map(|e| e.class).collect()
    }

    pub fn resume(&mut self, s: &Shared, classes: &[u16]) {
        (self.plans, self.hint, self.class_bits, self.tabled) = (s.plans.clone(), s.hint.clone(), s.class_bits, s.tabled);
        self.seed();
        let mut prev = NOCLASS as u32;
        for i in 0..MAX_EDICTS {
            prev = self.c.num(classes.get(i).map_or(prev, |&c| c as u32), 16, k(110), prev);
            if let Some(s) = self.cls.get(prev as usize) {
                let e = &mut self.ents[i];
                e.class = prev as u16;
                if !self.c.is_dry() {
                    e.mem.clone_from(&s.mem);
                    e.pt.clone_from(&s.pt);
                }
            }
        }
    }

    fn seed(&mut self) {
        let seed = |p: &Option<Arc<Plan>>| {
            let (w, n) = p.as_ref().map_or((0, 0), |p| (p.words as usize, p.props.len()));
            Ent { mem: vec![[0; 8]; w], pt: vec![0; n], ..Default::default() }
        };
        self.cls = self.plans.iter().map(seed).collect();
        self.te = self.plans.iter().map(seed).collect();
        self.ents.iter_mut().for_each(|e| e.class = NOCLASS);
    }

    pub fn run(&mut self, first: bool, stop: usize) {
        let total = self.c.len();
        self.c.limit = total;
        if first {
            self.c.bytes(1072, k(1), true);
        }
        while !self.c.over && self.c.pos < total {
            if E && self.tabled && self.c.pos / 8 >= stop {
                return;
            }
            let cmd = self.c.sym(8, mx(k(2), self.cmd));
            if !(1..=8).contains(&cmd) || cmd == 7 {
                break;
            }
            self.tick = self.c.val(32, mx(mx(k(3), cmd), self.cmd), self.tick);
            self.cmd = cmd;
            match cmd {
                1 | 2 => {
                    for i in 0..19 {
                        let (p, at) = (self.info[i][0], |j: usize| self.info[j][0]);
                        let alt = match i {
                            4..=6 => [self.uc[i - 2][0], p],
                            7..=9 => [at(i - 3), self.uc[i - 5][0]],
                            10..=18 => [at(i - 9), p],
                            _ => [p, p],
                        };
                        let alt = [alt[0].wrapping_sub(p), alt[1].wrapping_sub(p), 0];
                        self.c.pval(32, mx(k(4), i as u32), &mut self.info[i], alt);
                    }
                    for i in 0..2 {
                        let v = self.c.val(32, mx(k(5), i as u32), self.seq[i].wrapping_add(1));
                        self.seq[i] = v;
                    }
                    let n = self.len(0);
                    let sc = self.open(n * 8);
                    self.messages();
                    self.close(sc, k(6));
                }
                4 => {
                    let n = self.len(1);
                    self.c.bytes(n, k(7), true);
                }
                5 => {
                    self.seq[2] = self.c.val(32, k(8), self.seq[2].wrapping_add(1));
                    let n = self.len(2);
                    let sc = self.open(n * 8);
                    self.usercmd();
                    self.close(sc, k(9));
                }
                6 => {
                    let n = self.len(3);
                    let at = self.c.pos / 8;
                    self.c.bytes(n, k(20), true);
                    self.tables(at, n);
                }
                8 => {
                    let n = self.len(4);
                    self.c.bytes(n, k(21), true);
                }
                _ => {}
            }
        }
        (self.c.over, self.c.limit) = (false, total);
        self.c.fill(total - self.c.pos, k(22));
        self.c.sync();
    }

    fn tables(&mut self, at: usize, n: usize) {
        self.c.sync();
        let dt = Tables::parse(self.c.span(at, n));
        self.hint = dt.classes.iter().map(|c| c.as_ref()?.hint).collect();
        self.plans = dt.classes.iter().map(|c| c.as_ref()?.plan.clone()).collect();
        self.seed();
        self.tabled = true;
    }

    fn usercmd(&mut self) {
        const W: [u32; 14] = [32, 32, 32, 32, 32, 32, 32, 32, 32, 8, 11, 6, 16, 16];
        let mut i = 0;
        while i < 14 {
            let f = i as u32;
            let has = self.c.flag(mx(k(30), f));
            if has {
                let p = self.uc[i][0];
                let alt = match i {
                    0 | 1 => [1, 0],
                    2..=4 => [self.info[i + 2][0].wrapping_sub(p), self.info[i + 5][0].wrapping_sub(p)],
                    12.. => [p.wrapping_neg(), 0],
                    _ => [0, 0],
                };
                self.c.pval(W[i], mx(k(31), f), &mut self.uc[i], [alt[0], alt[1], 0]);
            }
            i += if i == 10 && !has { 2 } else { 1 };
        }
    }

    fn varint(&mut self, cx: u32) -> u32 {
        let mut v = 0;
        for i in 0..5 {
            let b = self.c.sym(8, mx(cx, i));
            v |= (b & 0x7f) << (7 * i);
            if b & 0x80 == 0 {
                break;
            }
        }
        v
    }

    fn misc(&mut self, i: usize, n: u32) -> u32 {
        self.misc[i] = self.c.val(n, k(40 + i as u32), self.misc[i]);
        self.misc[i]
    }

    fn blob(&mut self, bits: usize, kind: u32) {
        let sc = self.open(bits);
        self.c.fill(bits, kind);
        self.close(sc, kind);
    }

    fn coord(&mut self, cx: u32) {
        let f = self.c.sym(2, cx);
        if f != 0 {
            self.c.flag(mx(cx, 1));
            if f & 1 != 0 {
                self.c.val(14, mx(cx, 2), 0);
            }
            if f & 2 != 0 {
                self.c.sym(5, mx(cx, 3));
            }
        }
    }

    fn messages(&mut self) {
        let s = k(60);
        while !self.c.over && self.c.limit - self.c.pos >= 6 {
            let id = self.c.sym(6, mx(k(61), self.mid));
            self.mid = id;
            let cx = mx(k(62), id);
            match id {
                0 => {}
                1 | 4 | 7 => self.c.cstr(s),
                2 => {
                    self.c.val(32, cx, 0);
                    self.c.cstr(s);
                    self.c.flag(mx(cx, 1));
                }
                3 => {
                    let t = self.c.val(32, cx, self.ntick[0].wrapping_add(self.ntick[1]));
                    self.ntick = [t, t.wrapping_sub(self.ntick[0])];
                    self.misc(0, 16);
                    self.misc(1, 16);
                }
                5 => {
                    for _ in 0..self.c.sym(8, cx) {
                        self.c.cstr(s);
                        self.c.cstr(s);
                    }
                }
                6 => {
                    self.c.sym(8, cx);
                    self.misc(2, 32);
                }
                8 => {
                    let proto = self.c.val(16, cx, 24);
                    self.c.val(32, mx(cx, 1), 0);
                    self.c.sym(2, mx(cx, 2));
                    self.c.val(32, mx(cx, 3), 0);
                    let max = self.c.val(16, mx(cx, 4), 0);
                    self.class_bits = log2(max) + 1;
                    self.c.bytes(if proto >= 18 { 16 } else { 4 }, mx(cx, 5), false);
                    self.c.bytes(7, mx(cx, 6), false);
                    (0..4).for_each(|_| self.c.cstr(s));
                    self.c.flag(mx(cx, 7));
                }
                9 => {
                    self.c.flag(cx);
                    let n = self.c.val(16, mx(cx, 1), 0);
                    if n >= 0x8000 {
                        break;
                    }
                    self.blob(n as usize, mx(cx, 2));
                }
                10 => {
                    let n = self.c.val(16, cx, 0);
                    if !self.c.flag(mx(cx, 1)) {
                        let n = if n >= 0x8000 { 0 } else { n };
                        for i in 0..n {
                            self.c.val(log2(n) + 1, mx(cx, 2), i);
                            self.c.cstr(s);
                            self.c.cstr(s);
                        }
                    }
                }
                11 => _ = self.c.flag(cx),
                12 => {
                    self.c.cstr(s);
                    let max = self.c.val(16, cx, 0);
                    self.c.val(log2(max) + 1, mx(cx, 1), 0);
                    let n = self.varint(mx(cx, 2));
                    if self.c.flag(mx(cx, 3)) {
                        self.c.val(16, mx(cx, 4), 0);
                    }
                    self.c.flag(mx(cx, 5));
                    self.blob(n as usize, mx(cx, 6));
                }
                13 => {
                    let t = self.c.sym(5, cx);
                    if self.c.flag(mx(cx, 1)) {
                        self.c.val(16, mx(cx, 2), 0);
                    }
                    let n = self.c.val(20, mx(cx, 3), 0);
                    self.blob(n as usize, mx(mx(cx, 4), t));
                }
                14 => {
                    self.c.cstr(s);
                    if self.c.sym(8, cx) == 255 {
                        self.c.val(16, mx(cx, 1), 0);
                    }
                }
                15 => {
                    self.c.sym(8, cx);
                    self.c.sym(8, mx(cx, 1));
                    let n = self.misc(3, 16);
                    let sc = self.open(n as usize);
                    self.c.raw(n as usize);
                    self.close(sc, cx);
                }
                17 => {
                    let (count, n) = if self.c.flag(cx) {
                        (1, self.c.sym(8, mx(cx, 1)))
                    } else {
                        (self.c.sym(8, mx(cx, 2)), self.misc(4, 16))
                    };
                    let sc = self.open(n as usize);
                    self.sounds(count);
                    self.close(sc, mx(cx, 3));
                }
                18 => _ = self.misc(5, 11),
                19 | 20 => {
                    if id == 19 {
                        self.c.flag(cx);
                    }
                    (0..3).for_each(|i| _ = self.misc(6 + i, 16));
                }
                21 => {
                    let has = self.c.sym(3, cx);
                    for i in 0..3 {
                        if has >> i & 1 != 0 {
                            self.coord(mx(cx, 1));
                        }
                    }
                    self.c.val(9, mx(cx, 2), 0);
                    if self.c.flag(mx(cx, 3)) {
                        self.c.val(11, mx(cx, 4), 0);
                        self.c.val(13, mx(cx, 5), 0);
                    }
                    self.c.flag(mx(cx, 6));
                }
                23 => {
                    let t = self.c.sym(8, cx);
                    let n = self.c.val(11, mx(mx(cx, 1), t), self.um_len[t as usize]);
                    self.um_len[t as usize] = n;
                    let sc = self.open(n as usize);
                    self.c.bytes(n as usize / 8, mx(mx(cx, 2), t), false);
                    self.close(sc, mx(cx, 3));
                }
                24 => {
                    self.c.val(11, cx, 0);
                    let t = self.c.val(9, mx(cx, 1), 0);
                    let n = self.c.val(11, mx(cx, 2), 0);
                    let sc = self.open(n as usize);
                    self.c.bytes(n as usize / 8, mx(mx(cx, 3), t), false);
                    self.close(sc, mx(cx, 4));
                }
                25 => {
                    let n = self.misc(9, 11);
                    let sc = self.open(n as usize);
                    let e = self.c.sym(9, cx);
                    self.c.bytes((n as usize).saturating_sub(9) / 8, mx(mx(cx, 1), e), false);
                    self.close(sc, mx(cx, 2));
                }
                26 => self.entities(),
                27 => {
                    let count = self.c.sym(8, cx);
                    let n = self.varint(mx(cx, 1));
                    let sc = self.open(n as usize);
                    self.tempents(count);
                    self.close(sc, mx(cx, 2));
                }
                28 => _ = self.misc(10, 14),
                29 => {
                    self.c.val(16, cx, 0);
                    let n = self.c.val(16, mx(cx, 1), 0);
                    let sc = self.open(n as usize * 8);
                    self.c.bytes(n as usize, mx(cx, 2), true);
                    self.close(sc, mx(cx, 3));
                }
                30 => {
                    self.c.val(9, cx, 0);
                    let n = self.c.val(20, mx(cx, 1), 0);
                    self.blob(n as usize, mx(cx, 2));
                }
                31 => {
                    self.c.val(32, cx, 0);
                    self.c.cstr(s);
                }
                32 => {
                    let n = self.c.val(32, cx, 0) as usize;
                    if n == 0 || n > (self.c.limit - self.c.pos) / 8 {
                        break;
                    }
                    self.c.bytes(n, mx(cx, 1), true);
                }
                33 => {
                    self.c.flag(cx);
                    self.c.val(32, mx(cx, 1), 0);
                }
                _ => break,
            }
        }
    }

    fn sounds(&mut self, count: u32) {
        let h = k(100);
        let (mut ent, mut num, mut fl) = (0, 0, 0);
        for j in 0..count {
            if self.c.over {
                break;
            }
            let first = (j == 0) as u32;
            if self.c.flag(mx(mx(h, 0), first)) {
                let n = if self.c.flag(mx(h, 1)) { 5 } else { 11 };
                ent = self.c.val(n, mx(mx(h, 2), n), self.snd[0]);
                self.snd[0] = ent;
            }
            if self.c.flag(mx(mx(h, 4), first)) {
                num = self.c.val(14, mx(h, 5), self.snd[1]);
                self.snd[1] = num;
            }
            let sc = mx(h, 0x100 + num);
            if self.c.flag(mx(sc, 6)) {
                fl = self.c.val(11, mx(sc, 7), 0);
            }
            if self.c.flag(mx(sc, 8)) {
                self.c.sym(3, mx(sc, 9));
            }
            self.c.sym(2, mx(sc, 10));
            if fl == 4 {
                continue;
            }
            if !self.c.flag(mx(sc, 11)) && !self.c.flag(mx(sc, 12)) {
                self.c.val(10, mx(h, 13), 0);
            }
            for (i, n) in [7, 9, 8, 8, 13].into_iter().enumerate() {
                if self.c.flag(mx(sc, 14 + i as u32)) {
                    self.c.val(n, mx(sc, 20 + i as u32), 0);
                }
            }
            for a in 0..3 {
                if self.c.flag(mx(sc, 30 + a as u32)) {
                    let o = self.sorg[ent as usize % MAX_EDICTS][a];
                    self.sorg[ent as usize % MAX_EDICTS][a] = self.c.val(12, mx(h, 33 + a as u32), o);
                }
            }
            if self.c.flag(mx(sc, 36)) {
                self.c.val(12, mx(sc, 37), 0);
            }
        }
    }

    fn ent_header(&mut self, base: i32, pi: &mut usize, more: bool) -> Option<(i32, u8)> {
        let h = k(71);
        let ws = self.c.look(0, 2);
        let (n, woff) = (UBV[ws as usize], self.c.look(2, UBV[ws as usize]));
        let actual = if more { base as i64 + 1 + woff as i64 } else { i64::MAX };
        let canon = ws == sel_of(woff);
        let wk = if self.c.look(2 + n, 1) != 0 { 3 } else { 1 + self.c.look(3 + n, 1) as u8 };
        let (mut new, mut end, mut known) = (None, false, 0);
        loop {
            let Some(&(c, hist)) = self.ecands.get(*pi) else {
                end = self.c.bit(mx(h, 0x30000), !more as u32) != 0;
                break;
            };
            *pi += 1;
            if c as i32 <= base {
                continue;
            }
            let e = &self.ents[c as usize];
            let (re, was) = (((e.t.wrapping_sub(self.from) as i32) > 0) as u32, e.was);
            let l = self.c.line(mx(mx(h, e.class as u32), hist as u32 | re << 8));
            let here = canon && actual == c as i64;
            known = 1 + (self.c.bit_at(l, (here && wk == was) as u32) == 0) as u8;
            if known == 1 || self.c.bit_at(l + 2, here as u32) != 0 {
                new = Some(c as i32);
                break;
            }
            known = 0;
            if self.c.bit_at(l + 1, (more && actual > c as i64) as u32) != 0 {
                continue;
            }
            *pi -= 1;
            end = self.c.bit(mx(h, 0x30001), !more as u32) != 0;
            break;
        }
        if end {
            return None;
        }
        let (sel, off) = match new {
            Some(c) => (sel_of((c - base - 1) as u32), (c - base - 1) as u32),
            None => self.gap(ws, woff, h, [0x20010, 0x20020]),
        };
        if !self.c.room(2 + UBV[sel as usize]) {
            return None;
        }
        self.put_gap(0, 0, sel, off);
        Some((base.wrapping_add(1).wrapping_add(off as i32), known))
    }

    fn put_gap(&mut self, lead: u32, nl: u32, sel: u32, d: u32) {
        if sel < 3 {
            self.c.put(nl + 2 + UBV[sel as usize], lead | sel << nl | d << (nl + 2));
        } else {
            self.c.put(nl + 2, lead | sel << nl);
            self.c.put(32, d);
        }
    }

    fn gap(&mut self, ws: u32, wd: u32, h: u32, c: [u32; 2]) -> (u32, u32) {
        let sel = self.c.tree(ws, 2, mx(h, c[0]));
        (sel, self.c.num(wd, UBV[sel as usize], mx(mx(h, c[1]), sel), 0))
    }

    fn entities(&mut self) {
        let h = k(70);
        self.pe[0] = self.c.val(11, h, self.pe[0]);
        let delta = self.c.flag(mx(h, 1));
        self.from = self.ntick[0];
        if delta {
            self.from = self.c.val(32, mx(h, 2), self.ntick[0].wrapping_sub(self.pe[1]));
            self.pe[1] = self.ntick[0].wrapping_sub(self.from);
        }
        self.c.flag(mx(h, 3));
        let (wu, wn, at) = (self.c.look(0, 11), self.c.look(11, 20), self.c.pos);
        if !self.c.room(31) {
            return;
        }
        self.c.put(31, 0);
        self.c.flag(mx(h, 6));
        let (mut base, mut pi, mut count, start) = (-1i32, 0, 0, self.c.pos);
        self.nlist.clear();
        if self.c.is_dry() {
            count = self.dry_entities(wu);
        }
        let plans = std::mem::take(&mut self.plans);
        while !self.c.over && !self.bail && !self.c.is_dry() {
            let Some((new, known)) = self.ent_header(base, &mut pi, count < wu) else { break };
            (base, count) = (new, count + 1);
            let i = new as usize;
            let (class, was) = self.ents.get(i).map_or((NOCLASS, 0), |e| (e.class, e.was));
            let fc = self.c.line(mx(mx(h, 9), (class as u32) << 2 | was as u32));
            let (wl, w2) = (self.c.look(0, 1), self.c.look(1, 1));
            let wk = if wl != 0 { 3 } else { 1 + w2 as u8 };
            let kind = if known == 1 || (known == 0 && was != 0 && self.c.bit_at(fc, (wk == was) as u32) != 0) {
                was
            } else if self.c.bit_at(fc + 1, wl) != 0 {
                3
            } else {
                1 + self.c.bit_at(fc + 2, w2) as u8
            };
            let (leave, enter) = (kind == 3, kind == 2);
            let b2 = if leave { self.c.bit(mx(h, 10), w2) } else { enter as u32 };
            if !self.c.room(2) {
                break;
            }
            self.c.put(2, leave as u32 | b2 << 1);
            if i >= MAX_EDICTS {
                self.bail = true;
                break;
            }
            self.nlist.push(i as u16);
            if std::mem::replace(&mut self.ents[i].was, kind) != kind {
                self.ents[i].t = self.ntick[0];
                *self.nlist.last_mut().unwrap() |= FRESH;
            }
            if leave {
                continue;
            }
            if enter {
                let c = self.c.val(self.class_bits, mx(h, 12), class as u32) as u16;
                self.ents[i].serial = self.c.val(10, mx(h, 13), self.ents[i].serial);
                if c as usize >= plans.len() {
                    self.bail = true;
                    break;
                }
                if c != class {
                    let (e, s) = (&mut self.ents[i], &self.cls[c as usize]);
                    (e.class, e.fresh) = (c, true);
                    e.mem.clone_from(&s.mem);
                    e.pt.clone_from(&s.pt);
                    e.cands.clone_from(&s.cands);
                    e.ecands.clone_from(&s.ecands);
                    e.last.clear();
                }
            }
            let class = self.ents[i].class;
            let Some(plan) = plans.get(class as usize).and_then(Option::as_deref) else {
                self.bail = true;
                break;
            };
            let mut e = std::mem::take(&mut self.ents[i]);
            self.props(plan, &mut e, enter as u32);
            let s = &mut self.cls[class as usize];
            if enter {
                s.ecands.clone_from(&e.ecands);
                if std::mem::take(&mut e.fresh) {
                    s.mem.clone_from(&e.mem);
                }
            } else {
                s.cands.clone_from(&e.cands);
            }
            if e.t == self.ntick[0] {
                *self.nlist.last_mut().unwrap() |= FRESH;
            }
            self.ents[i] = e;
        }
        self.plans = plans;
        while delta && !self.bail && self.c.flag(mx(h, 14)) {
            self.c.val(11, mx(h, 15), 0);
        }
        let used = (self.c.pos - start) as u32;
        let u = if self.c.bit(mx(h, 4), (wu == count) as u32) != 0 { count } else { self.c.num(wu, 11, mx(h, 5), count) };
        let n = if self.c.bit(mx(h, 7), (wn == used) as u32) != 0 { used } else { self.c.num(wn, 20, mx(h, 8), used) };
        self.c.poke_at(at, 11, u);
        self.c.poke_at(at + 11, 20, n);
        (self.c.over, self.bail) = (false, false);
        self.c.fill(n.saturating_sub(used) as usize, mx(h, 16));
        if !self.c.is_dry() {
            age(&mut self.ecands, &self.nlist, &mut self.aged);
        }
    }

    fn dry_entities(&mut self, wu: u32) -> u32 {
        let plans = std::mem::take(&mut self.plans);
        let (mut base, mut count) = (-1i32, 0);
        while !self.c.over && !self.bail && count < wu {
            let n = UBV[self.c.look(0, 2) as usize];
            let (off, fl) = (self.c.look(2, n), self.c.look(2 + n, 2));
            if !self.c.room(2 + n) {
                break;
            }
            self.c.put(2 + n, 0);
            (base, count) = (base.wrapping_add(1).wrapping_add(off as i32), count + 1);
            if !self.c.room(2) {
                break;
            }
            self.c.put(2, 0);
            let i = base as usize;
            if i >= MAX_EDICTS {
                self.bail = true;
                break;
            }
            if fl & 1 != 0 {
                continue;
            }
            if fl & 2 != 0 {
                let c = self.c.val(self.class_bits, 0, 0) as u16;
                self.c.val(10, 0, 0);
                if c as usize >= plans.len() {
                    self.bail = true;
                    break;
                }
                self.ents[i].class = c;
            }
            let Some(plan) = plans.get(self.ents[i].class as usize).and_then(Option::as_deref) else {
                self.bail = true;
                break;
            };
            self.dry_props(plan);
        }
        self.plans = plans;
        count
    }

    fn dry_props(&mut self, plan: &Plan) {
        let mut last = -1i32;
        loop {
            if self.c.look(0, 1) == 0 {
                if self.c.room(1) {
                    self.c.put(1, 0);
                }
                return;
            }
            let n = UBV[self.c.look(1, 2) as usize];
            let d = self.c.look(3, n);
            if !self.c.room(3 + n) {
                return;
            }
            self.c.put(3 + n, 0);
            let i = last.wrapping_add(1).wrapping_add(d as i32);
            if i as u32 >= 4096 {
                return;
            }
            let Some(m) = plan.props.get(i as usize).and_then(|x| self.measure(plan, x, 0)) else {
                self.bail = true;
                return;
            };
            if !self.c.room(m) {
                return;
            }
            self.c.put(m, 0);
            last = i;
        }
    }

    fn tempents(&mut self, count: u32) {
        let h = k(80);
        let (plans, mut prev) = (std::mem::take(&mut self.plans), None);
        for _ in 0..count.max(1) {
            if self.c.over || self.bail {
                break;
            }
            if self.c.flag(h) {
                self.c.val(8, mx(h, 1), 0);
            }
            if self.c.flag(mx(h, 2)) {
                let id = self.c.val(self.class_bits, mx(h, 3), prev.map_or(0, |p| p as u32 + 1));
                prev = (id as usize).checked_sub(1);
            }
            let Some((p, plan)) = prev.and_then(|p| Some((p, plans.get(p)?.as_deref()?))) else {
                self.bail = true;
                break;
            };
            let mut e = std::mem::take(&mut self.te[p]);
            e.class = p as u16;
            self.props(plan, &mut e, 2);
            self.te[p] = e;
        }
        self.plans = plans;
    }

    fn props(&mut self, plan: &Plan, e: &mut Ent, mode: u32) {
        if self.c.is_dry() {
            return self.dry_props(plan);
        }
        let mut cur = std::mem::take(&mut self.scratch);
        cur.clear();
        self.epoch += 1;
        let cands = if mode == 1 { &e.ecands } else { &e.cands };
        let (mut last, mut pj, mut hit, h) = (-1i32, 0, 0, mx(mx(k(90), mode), e.class as u32));
        let (from, tick) = (self.from, self.ntick[0]);
        let resend = |pt: &[u32], i: usize| pt.get(i).is_some_and(|t| (t.wrapping_sub(from) as i32) > 0) as u32;
        let hp = self.hint.get(e.class as usize).copied().flatten().filter(|_| mode != 2).map(|p| p as usize);
        let (mut hv, mut hchg) = (None, false);
        self.dts = [0, e.dtp];
        if let Some(p) = hp {
            let (d, w) = (&plan.props[p], self.scan(plan, p));
            let hist = cands.binary_search_by_key(&(p as u16), |c| c.0).map_or(0x100, |k| cands[k].1 as u32);
            let ec = resend(&e.pt, p) | hist << 1;
            if self.c.bit(mx(mx(h, 0x3000), ec), w.is_some() as u32) != 0 {
                let (n, old) = (d.bits as u32, e.mem[d.at as usize][0]);
                (self.r, self.chg) = (ec & 0x1ff, false);
                let v = self.fieldv(w.unwrap_or(0), n, mx(mx(k(91), e.class as u32), p as u32), &mut e.mem[d.at as usize], 0);
                let st = v.wrapping_sub(old) & mask(n);
                let st = if st >> (n - 1) != 0 { st.wrapping_add(100) & mask(n) } else { st };
                (hv, hchg, self.dts[0]) = (Some(v), self.chg, if st <= 64 { st } else { 0 });
            }
        }
        let mut list = std::mem::take(&mut e.last);
        let rep = mode == 0 && !list.is_empty() && {
            let w = E && self.list_is(plan, &list);
            self.c.bit(mx(mx(h, 0x4000), e.rep as u32), w as u32) != 0
        };
        e.rep = rep;
        let mut ri = 0;
        loop {
            let (sel, d, fh) = if rep {
                let Some(&i) = list.get(ri) else {
                    if self.c.room(1) {
                        self.c.put(1, 0);
                    }
                    break;
                };
                ri += 1;
                while cands.get(pj).is_some_and(|c| c.0 < i) {
                    pj += 1;
                }
                let d = (i as i32 - last - 1) as u32;
                (sel_of(d), d, cands.get(pj).filter(|c| c.0 == i).map_or(0, |c| c.1 as u32))
            } else {
                let (whas, ws) = (self.c.look(0, 1), self.c.look(1, 2));
                let wd = self.c.look(3, UBV[ws as usize]);
                let actual = if whas != 0 { last as i64 + 1 + wd as i64 } else { i64::MAX };
                let canon = ws == sel_of(wd);
                let (mut found, mut end, mut fh) = (None, false, 0);
                loop {
                    let Some(&(c, hist)) = cands.get(pj) else {
                        end = self.c.bit(mx(h, 0x2000), (whas == 0) as u32) != 0;
                        break;
                    };
                    pj += 1;
                    if c as i32 <= last {
                        continue;
                    }
                    let cc = if hp == Some(c as usize) {
                        self.c.line(mx(mx(h, 0x3001), hv.is_some() as u32))
                    } else {
                        self.c.line(mx(mx(h, c as u32), hist as u32 | resend(&e.pt, c as usize) << 8)) + hit as usize
                    };
                    hit = self.c.bit_at(cc, (canon && actual == c as i64) as u32);
                    if hit != 0 {
                        (found, fh) = (Some(c as u32), hist as u32);
                        break;
                    }
                    if self.c.bit_at(cc + 2, (actual > c as i64 && whas != 0) as u32) != 0 {
                        continue;
                    }
                    pj -= 1;
                    end = self.c.bit(mx(h, 0x2001), (whas == 0) as u32) != 0;
                    break;
                }
                if end {
                    if self.c.room(1) {
                        self.c.put(1, 0);
                    }
                    break;
                }
                let (sel, d) = match found {
                    Some(c) => (sel_of(c - (last + 1) as u32), c - (last + 1) as u32),
                    None => self.gap(ws, wd, h, [0x2003, 0x2004]),
                };
                (sel, d, fh)
            };
            if !self.c.room(3 + UBV[sel as usize]) {
                break;
            }
            self.put_gap(1, 1, sel, d);
            let i = last.wrapping_add(1).wrapping_add(d as i32);
            if i as u32 >= 4096 {
                break;
            }
            let Some(dec) = plan.props.get(i as usize) else {
                self.bail = true;
                break;
            };
            last = i;
            cur.push(i as u16);
            (self.r, self.chg) = (resend(&e.pt, i as usize) | fh << 1, false);
            let n = dec.bits as u32;
            let known = hv.filter(|_| hp == Some(i as usize));
            if let Some(v) = known.filter(|&v| self.c.bit(mx(h, 0x3002), (self.c.look(0, n) == v) as u32) != 0) {
                if self.c.room(n) {
                    self.c.put(n, v);
                }
                self.chg = hchg;
            } else {
                self.value(plan, dec, mx(mx(k(91), e.class as u32), i as u32), &mut e.mem);
            }
            if self.chg {
                (e.pt[i as usize], e.t) = (tick, tick);
                *cur.last_mut().unwrap() |= FRESH;
            }
            if self.c.over || self.bail {
                break;
            }
        }
        age(if mode == 1 { &mut e.ecands } else { &mut e.cands }, &cur, &mut self.aged);
        if mode == 0 {
            list.clear();
            list.extend(cur.iter().map(|&x| x & !FRESH));
        }
        e.last = list;
        self.scratch = cur;
        if self.dts[0] > 0 {
            e.dtp = self.dts[0];
        }
        self.dts = [0; 2];
    }

    fn list_is(&self, plan: &Plan, list: &[u16]) -> bool {
        let (mut off, mut last) = (0, -1i64);
        for &want in list {
            let ws = self.c.look(off + 1, 2);
            let (n, d) = (UBV[ws as usize], self.c.look(off + 3, UBV[ws as usize]));
            if self.c.look(off, 1) == 0 || ws != sel_of(d) || last + 1 + d as i64 != want as i64 {
                return false;
            }
            off += 3 + n;
            let Some(m) = plan.props.get(want as usize).and_then(|p| self.measure(plan, p, off)) else { return false };
            (off, last) = (off + m, want as i64);
        }
        self.c.look(off, 1) == 0
    }

    fn scan(&self, plan: &Plan, want: usize) -> Option<u32> {
        let (mut off, mut last) = (0, -1i64);
        loop {
            if self.c.look(off, 1) == 0 {
                return None;
            }
            let n = UBV[self.c.look(off + 1, 2) as usize];
            let i = last + 1 + self.c.look(off + 3, n) as i64;
            off += 3 + n;
            let d = plan.props.get(i as usize).filter(|_| i <= want as i64)?;
            if i == want as i64 {
                return Some(self.c.look(off, d.bits as u32));
            }
            off += self.measure(plan, d, off)?;
            last = i;
        }
    }

    fn measure(&self, plan: &Plan, d: &Dec, off: u32) -> Option<u32> {
        if d.kind != DPT_ARRAY {
            return self.measure1(d, off);
        }
        let cb = log2(d.elements as u32) + 1;
        let (n, e) = (self.c.look(off, cb), &plan.elems[d.elem as usize]);
        if n > d.elements as u32 {
            return None;
        }
        (0..n).try_fold(cb, |a, _| Some(a + self.measure1(e, off + a)?))
    }

    fn measure1(&self, d: &Dec, off: u32) -> Option<u32> {
        let w = |off: u32| (d.wd >> (6 * self.c.look(off, 3)) & 63) as u32;
        Some(match d.kind {
            0 if d.flags & SPROP_NORMAL != 0 => 8 * (1 + (0..4).take_while(|i| self.c.look(off + 8 * i, 8) & 0x80 != 0).count() as u32),
            0 | 1 => w(off),
            2 | 3 => {
                let xy = w(off);
                let xy = xy + w(off + xy);
                xy + if d.kind == 3 { 0 } else if d.flags & SPROP_NORMAL != 0 { 1 } else { w(off + xy) }
            }
            4 => 9 + 8 * self.c.look(off, 9),
            _ => return None,
        })
    }

    fn fieldv(&mut self, v: u32, n: u32, cx: u32, s: &mut Slot, comp: usize) -> u32 {
        let (old, sib) = (s[0], self.sib[n.min(32) as usize][comp]);
        let [dt, dtp] = self.dts;
        let sc = if dt > 0 && dtp > 0 && dt != dtp && n > 1 {
            let st = ((s[1] << (32 - n)) as i32 >> (32 - n)) as f64;
            (st * dt as f64 / dtp as f64) as i64 as u32
        } else {
            s[1]
        };
        let alt = [if sib.0 == self.epoch { sib.1 } else { 0 }, self.ntick[0].wrapping_sub(s[2]), sc];
        self.c.kc = if comp > 0 { self.c.lastk } else { 0 };
        let v = self.c.pnum(v, n, cx, s, alt, self.r);
        if v != old {
            (s[2], self.chg) = (self.ntick[0], true);
        }
        self.sib[n.min(32) as usize][comp] = (self.epoch, v.wrapping_sub(old));
        v
    }

    fn field(&mut self, n: u32, cx: u32, s: &mut Slot, comp: usize) {
        if self.c.room(n) {
            let v = self.fieldv(self.c.get(n), n, cx, s, comp);
            self.c.put(n, v);
        }
    }

    fn value(&mut self, plan: &Plan, d: &Dec, cx: u32, mem: &mut [Slot]) {
        let at = d.at as usize;
        if d.kind != DPT_ARRAY {
            return self.scalar(d, cx, &mut mem[at..]);
        }
        let n = self.c.val(log2(d.elements as u32) + 1, cx, mem[at][0]);
        mem[at][0] = n;
        if n > d.elements as u32 {
            self.bail = true;
            return;
        }
        let e = &plan.elems[d.elem as usize];
        let ew = width(e.kind) as usize;
        for j in 0..n as usize {
            self.scalar(e, mx(cx, j as u32 + 1), &mut mem[at + 1 + j * ew..]);
        }
    }

    fn scalar(&mut self, d: &Dec, cx: u32, m: &mut [Slot]) {
        let n = d.bits as u32;
        match d.kind {
            0 if d.flags & SPROP_NORMAL != 0 => self.varint_prop(cx, &mut m[0]),
            0 if n <= 6 => {
                let v = self.c.sym(n, mx(cx, m[0][0] | (self.r & 15) << 8));
                self.chg |= std::mem::replace(&mut m[0][0], v) != v;
            }
            0 => self.field(n, cx, &mut m[0], 0),
            1 => self.float(d, cx, &mut m[0], 0),
            2 => {
                self.float(d, mx(cx, 1), &mut m[0], 0);
                self.float(d, mx(cx, 2), &mut m[1], 1);
                if d.flags & SPROP_NORMAL != 0 {
                    m[2][0] = self.c.sym(1, mx(mx(cx, 3), m[2][0]));
                } else {
                    self.float(d, mx(cx, 3), &mut m[2], 2);
                }
            }
            3 => {
                self.float(d, mx(cx, 1), &mut m[0], 0);
                self.float(d, mx(cx, 2), &mut m[1], 1);
            }
            4 => {
                m[0][0] = self.c.val(9, cx, m[0][0]);
                self.c.bytes(m[0][0] as usize, k(92), true);
                self.chg = true;
            }
            _ => self.bail = true,
        }
    }

    fn varint_prop(&mut self, cx: u32, s: &mut Slot) {
        let (mut wv, mut wn, mut w5) = (0, 0, 0);
        for i in 0..5 {
            let b = self.c.look(8 * i, 8);
            wn = i + 1;
            if i == 4 {
                w5 = b;
            } else {
                wv |= (b & 0x7f) << (7 * i);
            }
            if b & 0x80 == 0 {
                break;
            }
        }
        let v = self.fieldv(wv, 28, cx, s, 0);
        let canon = 1 + (v >= 1 << 7) as u32 + (v >= 1 << 14) as u32 + (v >= 1 << 21) as u32;
        let nb = (self.c.tree(wn - 1, 3, mx(mx(cx, 40), canon)) + 1).min(5);
        let b5 = if nb == 5 { self.c.tree(w5, 8, mx(cx, 41)) } else { 0 };
        if !self.c.room(8 * nb) {
            return;
        }
        for i in 0..nb.min(4) {
            self.c.put(8, v >> (7 * i) & 0x7f | ((i + 1 < nb) as u32) << 7);
        }
        if nb == 5 {
            self.c.put(8, b5);
        }
    }

    fn float(&mut self, d: &Dec, cx: u32, s: &mut Slot, comp: usize) {
        const N: u32 = 22;
        let (f, fc) = (d.flags, mx(cx, 40));
        match d.fl {
            Fl::Coord => {
                let wf = self.c.look(0, 2);
                let (wneg, at) = (if wf != 0 { self.c.look(2, 1) } else { 0 }, 2 + (wf != 0) as u32);
                let wi = if wf & 1 != 0 { self.c.look(at, 14) + 1 } else { 0 };
                let wfr = if wf & 2 != 0 { self.c.look(at + 14 * (wf & 1), 5) } else { 0 };
                let v = self.fieldv(sgn(wneg, wi << 5 | wfr, N), N, cx, s, comp);
                let (neg, mag) = unsgn(v, N);
                let canon = (mag >> 5 != 0) as u32 | ((mag & 31 != 0) as u32) << 1;
                let fl = if self.c.bit(mx(fc, 9), (wf == canon) as u32) != 0 { canon } else { self.c.tree(wf, 2, mx(fc, canon)) };
                let neg = if fl != 0 && mag == 0 { self.c.bit(mx(fc, 8), wneg) } else { neg };
                if !self.c.room(2 + (fl != 0) as u32 + 14 * (fl & 1) + 5 * (fl >> 1)) {
                    return;
                }
                self.c.put(2, fl);
                if fl != 0 {
                    self.c.put(1, neg);
                }
                if fl & 1 != 0 {
                    self.c.put(14, (mag >> 5).wrapping_sub(1));
                }
                if fl & 2 != 0 {
                    self.c.put(5, mag & 31);
                }
            }
            Fl::Integral => {
                let wf = self.c.look(0, 2);
                let raw = if wf & 2 != 0 { self.c.look(2, if wf & 1 != 0 { 12 } else { 15 }) } else { 0 };
                let v = self.fieldv(sgn(raw & 1, if wf & 2 != 0 { (raw >> 1) + 1 } else { 0 }, N), N, cx, s, comp);
                let (neg, mag) = unsgn(v, N);
                let guess = ((mag != 0) as u32) << 1 | s[3] & 1;
                let fl = if self.c.bit(mx(fc, 9), (wf == guess) as u32) != 0 { guess } else { self.c.tree(wf, 2, mx(fc, guess)) };
                s[3] = s[3] & !0xff | fl;
                let nb = if fl & 2 == 0 { 0 } else if fl & 1 != 0 { 12 } else { 15 };
                if !self.c.room(2 + nb) {
                    return;
                }
                self.c.put(2, fl);
                self.c.put(nb, mag.wrapping_sub(1) << 1 | neg);
            }
            Fl::CoordMp => {
                let fb = if f & SPROP_LOWPRECISION != 0 { 3 } else { 5 };
                let ibits = |fl: u32| if fl & 2 == 0 { 0 } else if fl & 1 != 0 { 11 } else { 14 };
                let wf = self.c.look(0, 3);
                let (ib, raw) = (ibits(wf), self.c.look(3, ibits(wf) + fb));
                let wmag = (if ib > 0 { ((raw & mask(ib)) + 1) << fb } else { 0 }) | raw >> ib;
                let v = self.fieldv(sgn(wf >> 2, wmag, N), N, cx, s, comp);
                let (neg, mag) = unsgn(v, N);
                let guess = s[3] & 1 | ((mag >> fb != 0) as u32) << 1 | neg << 2;
                let fl = if self.c.bit(mx(fc, 9), (wf == guess) as u32) != 0 { guess } else { self.c.tree(wf, 3, mx(fc, guess)) };
                s[3] = s[3] & !0xff | fl;
                let ib = ibits(fl);
                if !self.c.room(3 + ib + fb) {
                    return;
                }
                self.c.put(3, fl);
                let int = if ib > 0 { (mag >> fb).wrapping_sub(1) & mask(ib) } else { 0 };
                self.c.put(ib + fb, int | (mag & mask(fb)) << ib);
            }
            Fl::NoScale => {
                self.field(32, cx, s, comp);
            }
            Fl::Normal => {
                let (wneg, wm) = (self.c.look(0, 1), self.c.look(1, 11));
                let v = self.fieldv(sgn(wneg, wm, 13), 13, cx, s, comp);
                let (neg, mag) = unsgn(v, 13);
                let neg = if mag == 0 { self.c.bit(mx(fc, 8), wneg) } else { neg };
                if self.c.room(12) {
                    self.c.put(1, neg);
                    self.c.put(11, mag);
                }
            }
            Fl::Bits => {
                self.field(d.bits as u32, cx, s, comp);
            }
        }
    }
}
