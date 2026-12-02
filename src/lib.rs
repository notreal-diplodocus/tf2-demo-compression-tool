#![forbid(unsafe_code)]

mod codec;
mod fast;
mod rc;
mod tables;
mod walk;

use codec::Codec;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use walk::{Shared, Walk};

const MAGIC: &[u8; 4] = b"DKCA";
const VERSION: u8 = 7;
const HEAD: usize = 4 + 1 + 8 + 4;

fn crc32(b: &[u8]) -> u32 {
    let mut t = [[0u32; 256]; 8];
    for i in 0..256 {
        t[0][i] = (0..8).fold(i as u32, |c, _| if c & 1 != 0 { 0xedb8_8320 ^ c >> 1 } else { c >> 1 });
    }
    for i in 0..256 {
        for k in 1..8 {
            t[k][i] = t[k - 1][i] >> 8 ^ t[0][t[k - 1][i] as u8 as usize];
        }
    }
    let mut c = !0u32;
    let mut it = b.chunks_exact(8);
    for w in &mut it {
        let x = u64::from_le_bytes(w.try_into().unwrap()) ^ c as u64;
        c = (0..8).fold(0, |a, k| a ^ t[7 - k][(x >> (8 * k)) as u8 as usize]);
    }
    !it.remainder().iter().fold(c, |c, &x| t[0][(c as u8 ^ x) as usize] ^ c >> 8)
}

const CHUNK: usize = 16 << 20;
const ENTRY: usize = 8 + 8 + 8 + 4;

type Cut = (usize, usize, Vec<u16>);
type Part = (usize, Vec<u8>, Vec<u8>, u32);

fn plan(inp: &[u8], mut emit: impl FnMut(usize, Cut, &Arc<Shared>)) {
    let mut w = Walk::new(Codec::dry(inp));
    w.run(true, 0);
    let (n, s) = (w.c.pos / 8, Arc::new(w.shared()));
    emit(0, (0, n, vec![]), &s);
    if n < inp.len() {
        let mut i = 0;
        fast::cuts(inp, n, &s.plans, s.class_bits, w.classes(), CHUNK, |at, len, classes| {
            i += 1;
            emit(i, (at, len, classes), &s);
        });
    }
}

pub fn compress(inp: &[u8], threads: usize) -> Vec<u8> {
    let walk = |w: &mut Walk<true>, classes: &[u16], shared: Option<&Shared>| match shared {
        Some(s) => {
            w.resume(s, classes);
            w.run(false, CHUNK);
        }
        None => w.run(true, 0),
    };
    let job = |at: usize, classes: &[u16], shared: Option<&Shared>| {
        let mut w = Walk::new(Codec::enc(&inp[at..]));
        w.c.wstat = vec![[0; 5]; 1 << 16];
        walk(&mut w, classes, shared);
        let best = w.c.wstat.iter().map(|e| (1..5).fold(0, |b, i| if e[i] < e[b] { i } else { b }) as u8).collect();
        let mut w = Walk::new(Codec::enc(&inp[at..]));
        w.c.wbest = best;
        walk(&mut w, classes, shared);
        let n = w.c.pos / 8;
        let (rc, raw) = w.c.finish();
        ((n, rc, raw, crc32(&inp[at..at + n])), w)
    };
    let mut parts = Vec::<Part>::new();
    if threads > 1 {
        let mut cuts = vec![];
        plan(inp, |i, cut, sh| cuts.push((i, cut, sh.clone())));
        let (queue, done, bad) = (Mutex::new(cuts), Mutex::new(vec![]), AtomicBool::new(false));
        let work = || {
            while !bad.load(Ordering::Relaxed) {
                let Some((i, (at, n, classes), sh)) = queue.lock().unwrap().pop() else { break };
                let (part, _) = job(at, &classes, (i > 0).then_some(&*sh));
                bad.fetch_or(part.0 != n, Ordering::Relaxed);
                done.lock().unwrap().push((i, part));
            }
        };
        std::thread::scope(|s| {
            for _ in 1..threads.min(queue.lock().unwrap().len()) {
                s.spawn(work);
            }
            work();
        });
        if !bad.into_inner() {
            let mut done = done.into_inner().unwrap();
            done.sort_unstable_by_key(|p| p.0);
            parts.extend(done.into_iter().map(|p| p.1));
        }
    }
    if parts.is_empty() {
        let (mut at, mut classes, mut shared) = (0, vec![], None);
        loop {
            let (part, w) = job(at, &classes, shared.as_ref());
            (at, classes) = (at + part.0, w.classes());
            shared.get_or_insert_with(|| w.shared());
            parts.push(part);
            if at >= inp.len() {
                break;
            }
        }
    }
    let (mut table, mut body) = (vec![], vec![]);
    for (n, rc, raw, crc) in &parts {
        for v in [*n, rc.len(), raw.len()] {
            table.extend_from_slice(&(v as u64).to_le_bytes());
        }
        table.extend_from_slice(&crc.to_le_bytes());
        body.extend_from_slice(rc);
        body.extend_from_slice(raw);
    }
    let mut out = Vec::with_capacity(HEAD + table.len() + body.len());
    out.extend_from_slice(MAGIC);
    out.push(VERSION);
    out.extend_from_slice(&(inp.len() as u64).to_le_bytes());
    out.extend_from_slice(&(parts.len() as u32).to_le_bytes());
    out.extend_from_slice(&table);
    out.extend_from_slice(&body);
    out
}

pub fn decompress(z: &[u8], threads: usize) -> Result<Vec<u8>, &'static str> {
    if z.len() < HEAD || &z[..4] != MAGIC {
        return Err("not a DKCA file");
    }
    if z[4] != VERSION {
        return Err(if z[4] < VERSION { "older DKCA format: decode it with the dkca build that made it" } else { "newer DKCA format: update dkca" });
    }
    let u = |o: usize| z.get(o..o + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap()) as usize);
    let (len, n) = (u(5).unwrap(), u32::from_le_bytes(z[13..17].try_into().unwrap()) as usize);
    let (mut spans, mut at, mut sum) = (vec![], n.checked_mul(ENTRY).and_then(|t| t.checked_add(HEAD)).ok_or("bad table")?, 0usize);
    for i in 0..n {
        let e = HEAD + i * ENTRY;
        let (Some(nl), Some(nrc), Some(nraw)) = (u(e), u(e + 8), u(e + 16)) else { return Err("truncated") };
        let crc = u32::from_le_bytes(z.get(e + 24..e + 28).ok_or("truncated")?.try_into().unwrap());
        let end = at.checked_add(nrc).and_then(|x| x.checked_add(nraw)).filter(|&x| x <= z.len()).ok_or("truncated")?;
        sum = sum.checked_add(nl).ok_or("bad chunk length")?;
        spans.push((nl, at, at + nrc, end, crc));
        at = end;
    }
    if sum != len || spans.is_empty() {
        return Err("bad chunk length");
    }
    let mut out = vec![];
    out.try_reserve_exact(len).map_err(|_| "length too large")?;
    out.resize(len, 0);
    let (mut jobs, mut rest) = (vec![], out.as_mut_slice());
    for (i, (nl, a, b, end, crc)) in spans.into_iter().enumerate() {
        let (o, r) = rest.split_at_mut(nl);
        jobs.push((i, o, &z[a..b], &z[b..end], crc));
        rest = r;
    }
    type Job<'a> = (usize, &'a mut [u8], &'a [u8], &'a [u8], u32);
    let run = |(i, o, rc, raw, crc): Job, shared: Option<&Shared>| {
        let mut w = Walk::new(Codec::dec(rc, raw, o));
        match shared {
            Some(s) => {
                w.resume(s, &[]);
                w.run(false, usize::MAX);
            }
            None => w.run(true, usize::MAX),
        }
        (crc32(w.c.output()) == crc, (i == 0).then(|| w.shared()))
    };
    jobs.reverse();
    let (ok, shared) = run(jobs.pop().unwrap(), None);
    let (shared, queue, bad) = (shared.unwrap(), Mutex::new(jobs), AtomicBool::new(!ok));
    let work = || {
        loop {
            let Some(job) = queue.lock().unwrap().pop() else { break };
            if !run(job, Some(&shared)).0 {
                bad.store(true, Ordering::Relaxed);
            }
        }
    };
    std::thread::scope(|s| {
        for _ in 1..threads.min(queue.lock().unwrap().len()) {
            s.spawn(work);
        }
        work();
    });
    if bad.into_inner() { Err("CRC mismatch") } else { Ok(out) }
}
