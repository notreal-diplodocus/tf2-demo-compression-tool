use crate::codec::peek;
use std::sync::Arc;

pub const DPT_ARRAY: u8 = 5;
const DPT_DATATABLE: u8 = 6;
pub const SPROP_COORD: u16 = 2;
pub const SPROP_NOSCALE: u16 = 4;
pub const SPROP_NORMAL: u16 = 0x20;
const SPROP_EXCLUDE: u16 = 0x40;
const SPROP_INSIDEARRAY: u16 = 0x100;
const SPROP_CHANGES_OFTEN: u16 = 0x400;
const SPROP_COLLAPSIBLE: u16 = 0x1000;
pub const SPROP_COORD_MP: u16 = 0x2000;
pub const SPROP_LOWPRECISION: u16 = 0x4000;
pub const SPROP_INTEGRAL: u16 = 0x8000;
const NONE: u32 = u32::MAX;
const MAX_EXCLUDES: usize = 512;
const MAX_FLAT: usize = 4096;
const MAX_NODES: u32 = 256;
const MAX_DEPTH: u32 = 256;
const CAP: usize = 2047;
const MAX_WORDS: u32 = 1 << 13;
const MAX_TOTAL_WORDS: u32 = 1 << 20;
const MAX_STEPS: u64 = 1 << 22;

pub fn log2(x: u32) -> u32 {
    31 - (x | 1).leading_zeros()
}

pub fn width(kind: u8) -> u32 {
    match kind {
        2 => 3,
        3 => 2,
        _ => 1,
    }
}

type Span = (u32, u32);

#[derive(Clone, Copy)]
pub struct Dec {
    pub kind: u8,
    pub flags: u16,
    pub bits: u8,
    pub elements: u16,
    pub at: u32,
    pub elem: u32,
    pub fl: Fl,
    pub wd: u64,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Fl {
    Coord,
    Integral,
    CoordMp,
    NoScale,
    Normal,
    Bits,
}

fn fl(f: u16) -> Fl {
    if f & SPROP_COORD != 0 {
        Fl::Coord
    } else if f & SPROP_INTEGRAL != 0 {
        Fl::Integral
    } else if f & (SPROP_COORD_MP | SPROP_LOWPRECISION) != 0 {
        Fl::CoordMp
    } else if f & SPROP_NOSCALE != 0 {
        Fl::NoScale
    } else if f & SPROP_NORMAL != 0 {
        Fl::Normal
    } else {
        Fl::Bits
    }
}

fn widths(p: &Prop) -> u64 {
    let fb = if p.flags & SPROP_LOWPRECISION != 0 { 3 } else { 5 };
    let w = |i: u64| match (p.kind, fl(p.flags)) {
        (1..=3, Fl::Coord) => 2 + (i & 3 != 0) as u64 + 14 * (i & 1) + 5 * (i >> 1 & 1),
        (1..=3, Fl::Integral) => 2 + if i & 2 == 0 { 0 } else if i & 1 != 0 { 12 } else { 15 },
        (1..=3, Fl::CoordMp) => 3 + if i & 2 == 0 { 0 } else if i & 1 != 0 { 11 } else { 14 } + fb,
        (1..=3, Fl::NoScale) => 32,
        (1..=3, Fl::Normal) => 12,
        _ => p.bits as u64,
    };
    (0..8).rev().fold(0, |a, i| a << 6 | w(i))
}

#[derive(Default)]
pub struct Plan {
    pub props: Vec<Dec>,
    pub elems: Vec<Dec>,
    pub words: u32,
}

pub struct Class {
    pub plan: Option<Arc<Plan>>,
    pub hint: Option<u16>,
}

#[derive(Clone, Copy)]
struct Prop {
    kind: u8,
    flags: u16,
    bits: u8,
    elements: u16,
    name: Span,
    dt: Span,
    child: u32,
}

#[derive(Clone, Copy)]
struct Table {
    name: Span,
    needs: bool,
    first: u32,
    count: u32,
    flat: Option<(u32, u32)>,
}

struct Bits<'a> {
    b: &'a [u8],
    pos: usize,
    over: bool,
}

impl Bits<'_> {
    fn read(&mut self, n: u32) -> u32 {
        self.over |= self.pos + n as usize > self.b.len() * 8;
        if self.over {
            return 0;
        }
        let v = peek(self.b, self.pos, n);
        self.pos += n as usize;
        v
    }

    fn str(&mut self, text: &mut Vec<u8>) -> Span {
        let off = text.len();
        loop {
            let c = self.read(8) as u8;
            if c == 0 {
                return (off as u32, (text.len() - off) as u32);
            }
            if text.len() - off < CAP {
                text.push(c);
            }
        }
    }
}

#[derive(Default)]
pub struct Tables {
    text: Vec<u8>,
    tables: Vec<Table>,
    props: Vec<Prop>,
    pub classes: Vec<Option<Class>>,
}

fn same(a: &[u8], b: &[u8]) -> bool {
    a.eq_ignore_ascii_case(b)
}

fn sane(p: &Prop) -> bool {
    let special = SPROP_COORD | SPROP_COORD_MP | SPROP_LOWPRECISION | SPROP_INTEGRAL | SPROP_NOSCALE | SPROP_NORMAL;
    let max = match p.kind {
        0 if p.flags & SPROP_NORMAL == 0 => 32,
        1..=3 if p.flags & special == 0 => 31,
        0..=4 => return true,
        _ => return false,
    };
    (1..=max).contains(&p.bits)
}

impl Tables {
    fn text(&self, s: Span) -> &[u8] {
        &self.text[s.0 as usize..(s.0 + s.1) as usize]
    }

    fn find(&self, n: Span) -> u32 {
        let n = self.text(n);
        self.tables.iter().position(|t| same(self.text(t.name), n)).map_or(NONE, |i| i as u32)
    }

    pub fn parse(data: &[u8]) -> Self {
        let (mut d, mut r) = (Self::default(), Bits { b: data, pos: 0, over: false });
        while r.read(1) != 0 {
            let needs = r.read(1) != 0;
            d.read_table(&mut r, needs);
        }
        let n = r.read(16) as i16;
        let mut list = vec![None; n.max(0) as usize];
        for _ in 0..n.max(0) {
            let id = r.read(16) as i16;
            if id < 0 || id >= n {
                break;
            }
            r.str(&mut d.text);
            list[id as usize] = Some(r.str(&mut d.text));
        }
        d.link(&list);
        d
    }

    fn read_table(&mut self, r: &mut Bits, needs: bool) {
        let name = r.str(&mut self.text);
        let (first, count) = (self.props.len() as u32, r.read(10));
        for _ in 0..count {
            let kind = r.read(5) as u8;
            let (name, flags) = (r.str(&mut self.text), r.read(16) as u16);
            let mut p = Prop { kind, flags, bits: 0, elements: 0, name, dt: (0, 0), child: NONE };
            if kind == DPT_DATATABLE || flags & SPROP_EXCLUDE != 0 {
                p.dt = r.str(&mut self.text);
            } else if kind == DPT_ARRAY {
                p.elements = r.read(10) as u16;
            } else {
                r.read(32);
                r.read(32);
                p.bits = r.read(7) as u8;
            }
            self.props.push(p);
        }
        self.tables.push(Table { name, needs, first, count, flat: None });
    }

    fn link(&mut self, classes: &[Option<Span>]) {
        for i in 0..self.props.len() {
            if self.props[i].kind == DPT_DATATABLE {
                self.props[i].child = self.find(self.props[i].dt);
            }
        }
        let (n, mut flat, mut total) = (self.tables.len(), vec![], 0);
        let mut f = Flatten { done: vec![false; n], on_stack: vec![false; n], ..Default::default() };
        for t in 0..n {
            if self.tables[t].needs {
                self.tables[t].flat = f.run(self, t as u32, &mut flat);
            }
        }
        self.classes = (classes.iter())
            .map(|c| {
                let dt = (*c)?;
                let range = self.tables.get(self.find(dt) as usize).and_then(|t| t.flat);
                let ids = range.map_or(&[][..], |(a, b)| &flat[a as usize..b as usize]);
                let plan = range.and_then(|_| self.plan(ids)).filter(|p| (total += p.words, total <= MAX_TOTAL_WORDS).1).map(Arc::new);
                let hint = plan.as_ref().and_then(|p| {
                    let i = ids.iter().position(|&i| self.text(self.props[i as usize].name) == b"m_flSimulationTime")?;
                    let d = p.props[i];
                    (d.kind == 0 && d.flags & SPROP_NORMAL == 0 && d.bits > 6).then_some(i as u16)
                });
                Some(Class { plan, hint })
            })
            .collect();
    }

    fn plan(&self, ids: &[u32]) -> Option<Plan> {
        let dec = |p: &Prop| Dec { kind: p.kind, flags: p.flags, bits: p.bits, elements: p.elements, at: 0, elem: 0, fl: fl(p.flags), wd: widths(p) };
        let mut p = Plan::default();
        for &i in ids {
            let pr = &self.props[i as usize];
            let mut x = Dec { at: p.words, ..dec(pr) };
            p.words += width(x.kind);
            if x.kind == DPT_ARRAY {
                let t = self.props.get((i as usize).checked_sub(1)?).filter(|t| sane(t))?;
                x.elem = p.elems.len() as u32;
                p.words += x.elements as u32 * width(t.kind);
                p.elems.push(dec(t));
            } else if !sane(pr) {
                return None;
            }
            p.props.push(x);
        }
        (p.words <= MAX_WORDS).then_some(p)
    }
}

#[derive(Default)]
struct Flatten {
    done: Vec<bool>,
    on_stack: Vec<bool>,
    excludes: Vec<(Span, Span)>,
    ex: Vec<Span>,
    scratch: Vec<u32>,
    out: Vec<u32>,
    nodes: u32,
    steps: u64,
}

impl Flatten {
    fn run(&mut self, d: &mut Tables, root: u32, flat: &mut Vec<u32>) -> Option<(u32, u32)> {
        self.nodes = 0;
        self.excludes.clear();
        self.out.clear();
        let r = self.arrays(d, root, 0).and_then(|_| {
            self.gather(d, root, 0)?;
            self.node(d, root, 0)
        });
        if r.is_none() {
            self.on_stack.fill(false);
            self.scratch.clear();
            self.ex.clear();
            return None;
        }
        let (f, mut s) = (&mut self.out, 0);
        for i in 0..f.len() {
            if d.props[f[i] as usize].flags & SPROP_CHANGES_OFTEN != 0 {
                f.swap(i, s);
                s += 1;
            }
        }
        let start = flat.len() as u32;
        flat.extend_from_slice(f);
        Some((start, flat.len() as u32))
    }

    fn enter(&mut self, d: &Tables, t: u32, depth: u32) -> Option<()> {
        self.steps += 1 + d.tables[t as usize].count as u64;
        (self.steps <= MAX_STEPS && depth <= MAX_DEPTH && !std::mem::replace(&mut self.on_stack[t as usize], true)).then_some(())
    }

    fn arrays(&mut self, d: &mut Tables, t: u32, depth: u32) -> Option<()> {
        if std::mem::replace(&mut self.done[t as usize], true) {
            return Some(());
        }
        if depth > MAX_DEPTH {
            return None;
        }
        let tb = d.tables[t as usize];
        for i in tb.first as usize..(tb.first + tb.count) as usize {
            match d.props[i].kind {
                DPT_ARRAY if i == tb.first as usize => return None,
                DPT_ARRAY => d.props[i - 1].flags |= SPROP_INSIDEARRAY,
                DPT_DATATABLE if d.props[i].child != NONE => self.arrays(d, d.props[i].child, depth + 1)?,
                _ => {}
            }
        }
        Some(())
    }

    fn gather(&mut self, d: &Tables, t: u32, depth: u32) -> Option<()> {
        self.enter(d, t, depth)?;
        let tb = d.tables[t as usize];
        for p in &d.props[tb.first as usize..(tb.first + tb.count) as usize] {
            if p.flags & SPROP_EXCLUDE != 0 {
                if self.excludes.len() >= MAX_EXCLUDES {
                    return None;
                }
                self.excludes.push((p.dt, p.name));
            } else if p.child != NONE {
                self.gather(d, p.child, depth + 1)?;
            }
        }
        self.on_stack[t as usize] = false;
        Some(())
    }

    fn node(&mut self, d: &Tables, t: u32, depth: u32) -> Option<()> {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return None;
        }
        let start = self.scratch.len();
        self.iterate(d, t, depth)?;
        if self.out.len() + self.scratch.len() - start >= MAX_FLAT {
            return None;
        }
        self.out.extend(self.scratch.drain(start..));
        Some(())
    }

    fn iterate(&mut self, d: &Tables, t: u32, depth: u32) -> Option<()> {
        self.enter(d, t, depth)?;
        let tb = d.tables[t as usize];
        let (ex0, tname) = (self.ex.len(), d.text(tb.name));
        self.ex.extend(self.excludes.iter().filter(|e| same(d.text(e.0), tname)).map(|e| e.1));
        self.steps += (self.excludes.len() + tb.count as usize * (self.ex.len() - ex0)) as u64;
        for i in tb.first..tb.first + tb.count {
            let p = &d.props[i as usize];
            if p.flags & (SPROP_EXCLUDE | SPROP_INSIDEARRAY) != 0 || self.ex[ex0..].iter().any(|&e| same(d.text(e), d.text(p.name))) {
                continue;
            }
            if p.kind != DPT_DATATABLE {
                self.scratch.push(i);
            } else if p.child != NONE && p.flags & SPROP_COLLAPSIBLE != 0 {
                self.iterate(d, p.child, depth + 1)?;
            } else if p.child != NONE {
                self.node(d, p.child, depth + 1)?;
            }
        }
        self.ex.truncate(ex0);
        self.on_stack[t as usize] = false;
        Some(())
    }
}
