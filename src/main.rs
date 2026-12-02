#![forbid(unsafe_code)]

use dkca::{compress, decompress};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Instant;

const USAGE: &str = "\
usage: dkca [-r] [-t N] <file or folder>...
  demo.dem    compress to demo.dkca beside it
  demo.dkca   decompress to demo.dem beside it
  folder      every .dem and .dkca inside, subfolders too, each as above
  -r          replace: delete the original once the new file is written
  -t N        worker threads, default 1; output is identical for any N
Existing outputs are skipped. Dropping files or folders on dkca.exe does the same.";

fn main() {
    let (mut a, mut threads, mut args) = (vec![], 1, std::env::args().skip(1));
    while let Some(x) = args.next() {
        if x != "-t" && x != "--threads" {
            a.push(x);
            continue;
        }
        threads = args.next().and_then(|n| n.parse().ok()).filter(|&n| n > 0).unwrap_or_else(|| {
            eprintln!("-t needs a thread count of 1 or more");
            std::process::exit(2)
        });
    }
    let flag = |x: &String| x == "-r" || x == "--replace";
    let (replace, mut files) = (a.iter().any(flag), vec![]);
    for p in a.iter().filter(|x| !flag(x)) {
        let p = PathBuf::from(p);
        if p.is_dir() { demos(&p, &mut files) } else { files.push(p) }
    }
    if files.is_empty() {
        eprintln!("{}", if a.iter().any(|x| !flag(x)) { "no .dem or .dkca files found" } else { USAGE });
        std::process::exit(2);
    }
    let mut bad = 0;
    for f in &files {
        match one(f, replace, threads) {
            Ok(msg) => println!("{msg}"),
            Err(e) => {
                bad += 1;
                eprintln!("{}: {e}", f.display());
            }
        }
    }
    if bad > 0 {
        eprintln!("{bad} of {} failed", files.len());
        std::process::exit(1);
    }
}

fn demos(d: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(d) else { return out.push(d.into()) };
    for e in rd.flatten() {
        let p = e.path();
        if e.file_type().is_ok_and(|t| t.is_dir()) {
            demos(&p, out);
        } else if p.extension().is_some_and(|x| x.eq_ignore_ascii_case("dem") || x.eq_ignore_ascii_case("dkca")) {
            out.push(p);
        }
    }
}

fn one(p: &Path, replace: bool, threads: usize) -> Result<String, String> {
    let b = std::fs::read(p).map_err(|e| e.to_string())?;
    let packed = b.starts_with(b"DKCA");
    let out = p.with_extension(if packed { "dem" } else { "dkca" });
    let name = |p: &Path| p.file_name().map_or_else(|| p.display().to_string(), |n| n.to_string_lossy().into_owned());
    if out == p {
        return Err(format!("content does not match the .{} extension", if packed { "dem" } else { "dkca" }));
    }
    if out.exists() {
        return Ok(format!("{} skipped: {} exists", name(p), name(&out)));
    }
    let t0 = Instant::now();
    let (data, secs) = if packed {
        let d = decompress(&b, threads)?;
        (d, t0.elapsed().as_secs_f64())
    } else {
        let z = compress(&b, threads);
        let secs = t0.elapsed().as_secs_f64();
        if !decompress(&z, threads).is_ok_and(|x| x == b) {
            return Err("roundtrip failed, nothing written".into());
        }
        (z, secs)
    };
    let mut tmp = out.clone().into_os_string();
    tmp.push(".part");
    let put = || -> std::io::Result<()> {
        let mut f = std::fs::File::create(&tmp)?;
        f.write_all(&data)?;
        f.sync_all()?;
        std::fs::rename(&tmp, &out)
    };
    if let Err(e) = put() {
        let _ = std::fs::remove_file(&tmp);
        return Err(e.to_string());
    }
    if replace {
        std::fs::remove_file(p).map_err(|e| format!("wrote {}, original kept: {e}", name(&out)))?;
    }
    let mb = |n: usize| n as f64 / 1e6;
    let raw = if packed { data.len() } else { b.len() };
    let saved = if packed { String::new() } else { format!("  {:.1}% saved", 100.0 - 100.0 * data.len() as f64 / raw.max(1) as f64) };
    let gone = if replace { ", original deleted" } else { "" };
    Ok(format!(
        "{} -> {}  {:.2} MB -> {:.2} MB{saved}  {:.2}s ({:.1} MB/s){gone}",
        name(p),
        name(&out),
        mb(b.len()),
        mb(data.len()),
        secs,
        mb(raw) / secs.max(1e-9)
    ))
}
