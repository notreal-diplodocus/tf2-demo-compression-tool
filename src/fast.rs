use std::sync::Arc;
use crate::tables::{DPT_ARRAY, Dec, Plan, SPROP_COORD, SPROP_COORD_MP, SPROP_INTEGRAL, SPROP_LOWPRECISION, SPROP_NORMAL, SPROP_NOSCALE, Tables, log2};

const MAX_EDICTS: usize = 2048;

struct R<'a> {
    b: &'a [u8],
    pos: usize,
}

impl R<'_> {
    #[inline(always)]
    fn peek(&self, at: usize, n: u32) -> u32 {
        let i = at >> 3;
        let w = match self.b.get(i..i + 8) {
            Some(s) => u64::from_le_bytes(s.try_into().unwrap()),
            None => {
                let mut t = [0; 8];
                let s = self.b.get(i..).unwrap_or(&[]);
                t[..s.len()].copy_from_slice(s);
                u64::from_le_bytes(t)
            }
        };
        (w >> (at & 7)) as u32 & ((1u64 << n) - 1) as u32
    }

    #[inline(always)]
    fn get(&mut self, n: u32) -> u32 {
        let v = self.peek(self.pos, n);
        self.pos += n as usize;
        v
    }

    fn cstr(&mut self, end: usize) {
        while self.pos + 8 <= end && self.get(8) != 0 {}
    }

    fn varint(&mut self) -> u32 {
        let mut v = 0;
        for i in 0..5 {
            let b = self.get(8);
            v |= (b & 0x7f) << (7 * i);
            if b & 0x80 == 0 {
                break;
            }
        }
        v
    }
}

#[derive(Clone, Copy)]
struct F {
    w: [u8; 8],
}

#[derive(Clone, Copy)]
enum Op {
    Scalar(F),
    Vec3(F, bool),
    VecXY(F),
    Varint,
    Str,
    Array(u8, u16, F),
    Bad,
}

fn float(d: &Dec) -> F {
    let f = d.flags;
    let w = if f & SPROP_COORD != 0 {
        std::array::from_fn(|i| 2 + (i & 3 != 0) as u8 + 14 * (i & 1) as u8 + 5 * (i >> 1 & 1) as u8)
    } else if f & SPROP_INTEGRAL != 0 {
        std::array::from_fn(|i| 2 + if i & 2 == 0 { 0 } else if i & 1 != 0 { 12 } else { 15 })
    } else if f & (SPROP_COORD_MP | SPROP_LOWPRECISION) != 0 {
        let fb = if f & SPROP_LOWPRECISION != 0 { 3 } else { 5 };
        std::array::from_fn(|i| 3 + if i & 2 == 0 { 0 } else if i & 1 != 0 { 11 } else { 14 } + fb)
    } else if f & SPROP_NOSCALE != 0 {
        [32; 8]
    } else if f & SPROP_NORMAL != 0 {
        [12; 8]
    } else {
        [d.bits; 8]
    };
    F { w }
}

fn op(plan: &Plan, d: &Dec) -> Op {
    match d.kind {
        0 if d.flags & SPROP_NORMAL != 0 => Op::Varint,
        0 => Op::Scalar(F { w: [d.bits; 8] }),
        1 => Op::Scalar(float(d)),
        2 => Op::Vec3(float(d), d.flags & SPROP_NORMAL != 0),
        3 => Op::VecXY(float(d)),
        4 => Op::Str,
        DPT_ARRAY => {
            let e = &plan.elems[d.elem as usize];
            let cb = log2(d.elements as u32) as u8 + 1;
            match e.kind {
                0 if e.flags & SPROP_NORMAL == 0 => Op::Array(cb, d.elements, F { w: [e.bits; 8] }),
                1 => Op::Array(cb, d.elements, float(e)),
                _ => Op::Bad,
            }
        }
        _ => Op::Bad,
    }
}

impl R<'_> {
    #[inline(always)]
    fn win(&self, at: usize) -> u64 {
        let i = at >> 3;
        let w = match self.b.get(i..i + 8) {
            Some(s) => u64::from_le_bytes(s.try_into().unwrap()),
            None => self.peek(at & !7, 32) as u64 | (self.peek((at & !7) + 32, 32) as u64) << 32,
        };
        w >> (at & 7)
    }

    #[inline(always)]
    fn fw(&self, f: F, w: u64, at: usize, off: usize) -> usize {
        f.w[if off <= 54 { w >> off & 7 } else { self.peek(at + off, 3) as u64 } as usize] as usize
    }

    #[inline(always)]
    fn value(&mut self, op: Op) -> bool {
        let (at, w) = (self.pos, self.win(self.pos));
        match op {
            Op::Scalar(f) => self.pos += f.w[(w & 7) as usize] as usize,
            Op::VecXY(f) => {
                let a = self.fw(f, w, at, 0);
                self.pos += a + self.fw(f, w, at, a);
            }
            Op::Vec3(f, normal) => {
                let a = self.fw(f, w, at, 0);
                let b = a + self.fw(f, w, at, a);
                self.pos += b + if normal { 1 } else { self.fw(f, w, at, b) };
            }
            Op::Varint => {
                self.varint();
            }
            Op::Str => self.pos += 9 + 8 * (w & 0x1ff) as usize,
            Op::Array(cb, max, f) => {
                let n = self.get(cb as u32);
                if n > max as u32 {
                    return false;
                }
                for _ in 0..n {
                    self.pos += f.w[self.peek(self.pos, 3) as usize] as usize;
                }
            }
            Op::Bad => return false,
        }
        true
    }

    fn props(&mut self, (ds, ops): &(Vec<u64>, Vec<Op>), end: usize) -> bool {
        let mut last = -1i64;
        while self.pos < end {
            let w = self.win(self.pos);
            let next = ds.get((last + 1) as usize).copied();
            if w & 1 == 0 {
                self.pos += 1;
                return true;
            }
            let n = 0x0020_000c_0008_0004u64 >> (16 * (w >> 1 & 3)) & 0xff;
            let gap = (w >> 3 & ((1u64 << n) - 1)) as i64;
            last += 1 + gap;
            let Some(d) = (if gap == 0 { next } else { ds.get(last as usize).copied() }) else { return last >= 4096 };
            let h = 3 + n as usize;
            if d >> 63 == 0 {
                self.pos += h + (d >> (6 * (w >> h & 7)) & 63) as usize;
            } else {
                self.pos += h;
                if !self.value(ops[last as usize]) {
                    return false;
                }
            }
        }
        false
    }
}

fn desc(op: &Op) -> u64 {
    match op {
        Op::Scalar(f) => f.w.iter().rev().fold(0, |a, &x| a << 6 | x as u64),
        _ => 1 << 63,
    }
}

struct Parser<'a> {
    r: R<'a>,
    ops: Vec<(Vec<u64>, Vec<Op>)>,
    class_bits: u32,
    ents: Vec<u16>,
}

impl Parser<'_> {
    fn tables(&mut self, at: usize, n: usize) {
        let dt = Tables::parse(&self.r.b[at.min(self.r.b.len())..(at + n).min(self.r.b.len())]);
        self.ops = compile(dt.classes.iter().map(|c| c.as_ref().and_then(|c| c.plan.as_deref())));
        self.ents.fill(u16::MAX);
    }

    fn record(&mut self) -> bool {
        let total = self.r.b.len() * 8;
        if self.r.pos + 40 > total {
            return false;
        }
        let cmd = self.r.get(8);
        if !(1..=8).contains(&cmd) || cmd == 7 {
            return false;
        }
        self.r.pos += 32;
        match cmd {
            1 | 2 => {
                self.r.pos += 21 * 32;
                let n = self.r.get(32) as usize;
                let end = (self.r.pos + 8 * n).min(total);
                self.messages(end);
                self.r.pos = end;
            }
            4 | 8 => {
                let n = self.r.get(32) as usize;
                self.r.pos += 8 * n;
            }
            5 => {
                self.r.pos += 32;
                let n = self.r.get(32) as usize;
                self.r.pos += 8 * n;
            }
            6 => {
                let n = self.r.get(32) as usize;
                self.tables(self.r.pos / 8, n);
                self.r.pos += 8 * n;
            }
            _ => {}
        }
        true
    }

    fn messages(&mut self, end: usize) {
        while end.saturating_sub(self.r.pos) >= 6 {
            let r = &mut self.r;
            match r.get(6) {
                0 => {}
                1 | 4 | 7 => r.cstr(end),
                2 => {
                    r.pos += 32;
                    r.cstr(end);
                    r.pos += 1;
                }
                3 => r.pos += 64,
                5 => {
                    for _ in 0..r.get(8) {
                        r.cstr(end);
                        r.cstr(end);
                    }
                }
                6 => r.pos += 40,
                8 => {
                    let proto = r.get(16);
                    r.pos += 34;
                    r.pos += 32;
                    self.class_bits = log2(r.get(16)) + 1;
                    r.pos += 8 * (if proto >= 18 { 16 } else { 4 } + 7);
                    (0..4).for_each(|_| r.cstr(end));
                    r.pos += 1;
                }
                9 => {
                    r.pos += 1;
                    let n = r.get(16);
                    if n >= 0x8000 {
                        break;
                    }
                    r.pos += n as usize;
                }
                10 => {
                    let n = r.get(16);
                    if r.get(1) == 0 {
                        let n = if n >= 0x8000 { 0 } else { n };
                        for _ in 0..n {
                            r.pos += log2(n) as usize + 1;
                            r.cstr(end);
                            r.cstr(end);
                        }
                    }
                }
                11 => r.pos += 1,
                12 => {
                    r.cstr(end);
                    let max = r.get(16);
                    r.pos += log2(max) as usize + 1;
                    let n = r.varint();
                    if r.get(1) != 0 {
                        r.pos += 16;
                    }
                    r.pos += 1 + n as usize;
                }
                13 => {
                    r.pos += 5;
                    if r.get(1) != 0 {
                        r.pos += 16;
                    }
                    let n = r.get(20);
                    r.pos += n as usize;
                }
                14 => {
                    r.cstr(end);
                    if r.get(8) == 255 {
                        r.pos += 16;
                    }
                }
                15 => {
                    r.pos += 16;
                    let n = r.get(16);
                    r.pos += n as usize;
                }
                17 => {
                    let n = if r.get(1) != 0 { r.get(8) } else { r.pos += 8; r.get(16) };
                    r.pos += n as usize;
                }
                18 => r.pos += 11,
                19 => r.pos += 49,
                20 => r.pos += 48,
                21 => {
                    let has = r.get(3);
                    for i in 0..3 {
                        if has >> i & 1 != 0 {
                            let f = r.get(2);
                            if f != 0 {
                                r.pos += 1 + 14 * (f & 1) as usize + 5 * (f >> 1) as usize;
                            }
                        }
                    }
                    r.pos += 9;
                    if r.get(1) != 0 {
                        r.pos += 24;
                    }
                    r.pos += 1;
                }
                23 => {
                    r.pos += 8;
                    let n = r.get(11);
                    r.pos += n as usize;
                }
                24 => {
                    r.pos += 20;
                    let n = r.get(11);
                    r.pos += n as usize;
                }
                25 => {
                    let n = r.get(11);
                    r.pos += n as usize;
                }
                26 => self.entities(),
                27 => {
                    let count = r.get(8);
                    let n = r.varint() as usize;
                    let end = r.pos + n;
                    self.tempents(count, end);
                    self.r.pos = end;
                }
                28 => r.pos += 14,
                29 => {
                    r.pos += 16;
                    let n = r.get(16);
                    r.pos += 8 * n as usize;
                }
                30 => {
                    r.pos += 9;
                    let n = r.get(20);
                    r.pos += n as usize;
                }
                31 => {
                    r.pos += 32;
                    r.cstr(end);
                }
                32 => {
                    let n = r.get(32) as usize;
                    if n == 0 || n > end.saturating_sub(r.pos) / 8 {
                        break;
                    }
                    r.pos += 8 * n;
                }
                33 => r.pos += 33,
                _ => break,
            }
        }
    }

    fn entities(&mut self) {
        let r = &mut self.r;
        r.pos += 11;
        if r.get(1) != 0 {
            r.pos += 32;
        }
        r.pos += 1;
        let (wu, wn) = (r.get(11), r.get(20) as usize);
        r.pos += 1;
        let (start, mut base) = (r.pos, -1i64);
        let end = start + wn;
        for _ in 0..wu {
            let r = &mut self.r;
            let w = r.win(r.pos);
            let n = 0x0020_000c_0008_0004u64 >> (16 * (w & 3)) & 0xff;
            base += 1 + (w >> 2 & ((1u64 << n) - 1)) as i64;
            let fl = w >> (2 + n) & 3;
            r.pos += 4 + n as usize;
            let i = base as usize;
            if i >= MAX_EDICTS || r.pos > end {
                break;
            }
            if fl & 1 != 0 {
                continue;
            }
            if fl & 2 != 0 {
                let c = r.get(self.class_bits) as usize;
                r.pos += 10;
                if c >= self.ops.len() {
                    break;
                }
                self.ents[i] = c as u16;
            }
            let Some(ops) = self.ops.get(self.ents[i] as usize) else { break };
            if !self.r.props(ops, end) {
                break;
            }
        }
        self.r.pos = end;
    }

    fn tempents(&mut self, count: u32, end: usize) {
        let mut prev = None;
        for _ in 0..count.max(1) {
            let r = &mut self.r;
            if r.get(1) != 0 {
                r.pos += 8;
            }
            if r.get(1) != 0 {
                prev = (r.get(self.class_bits) as usize).checked_sub(1);
            }
            let Some(ops) = prev.and_then(|p| self.ops.get(p)) else { return };
            if !self.r.props(ops, end) {
                return;
            }
        }
    }
}

type Ops = Vec<(Vec<u64>, Vec<Op>)>;

fn compile<'a>(plans: impl Iterator<Item = Option<&'a Plan>>) -> Ops {
    plans
        .map(|p| {
            p.map_or_else(Default::default, |p| {
                let o: Vec<Op> = p.props.iter().map(|d| op(p, d)).collect();
                (o.iter().map(desc).collect(), o)
            })
        })
        .collect()
}

pub fn cuts(inp: &[u8], from: usize, plans: &[Option<Arc<Plan>>], class_bits: u32, classes: Vec<u16>, chunk: usize, mut emit: impl FnMut(usize, usize, Vec<u16>)) {
    let ops = compile(plans.iter().map(|p| p.as_deref()));
    let mut p = Parser { r: R { b: inp, pos: from * 8 }, ops: vec![], class_bits, ents: classes.clone() };
    let mut first = classes;
    let mut start = from;
    loop {
        p.ops.clone_from(&ops);
        p.class_bits = class_bits;
        p.ents.resize(MAX_EDICTS, u16::MAX);
        p.ents.iter_mut().for_each(|c| *c = if (*c as usize) < plans.len() { *c } else { u16::MAX });
        while p.r.pos / 8 - start < chunk && p.record() {}
        let end = if p.r.pos / 8 - start >= chunk && p.r.pos / 8 < inp.len() { p.r.pos / 8 } else { inp.len() };
        emit(start, end - start, std::mem::replace(&mut first, p.ents.clone()));
        if end >= inp.len() {
            return;
        }
        start = end;
    }
}
