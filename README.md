# dkca

Lossless compressor for Team Fortress 2 demo files (`.dem`). It shrinks a demo to about 14% of its size and restores it bit for bit.

## Usage

```
dkca [-r] [-t N] <file or folder>...
```

| Input | Result |
|---|---|
| `demo.dem` | writes `demo.dkca` beside it |
| `demo.dkca` | writes `demo.dem` beside it |
| folder | every `.dem` and `.dkca` inside, subfolders included |

| Option | Meaning |
|---|---|
| `-t N` | worker threads (default 1). Output is identical for any `N`. |
| `-r` | delete the original once the new file is written |

Existing outputs are skipped. Every compressed file is decoded and compared with the original before it is written. Dropping files or folders onto `dkca.exe` does the same as passing them on the command line.

Build with `cargo build --release`.

## Performance

Measured on a Ryzen 7 9800X3D (8 cores, 16 threads). Times are the best of two runs. Every file round-tripped to identical bytes.

| Demo | Original | Compressed | Ratio | Compress, 1 thread | Compress, 16 threads | Decompress, 1 thread | Decompress, 16 threads |
|---|---|---|---|---|---|---|---|
| Large (plr_hightower) | 319.0 MB | 42.9 MB | 13.4% | 10.13 s | 2.07 s | 5.01 s | 0.79 s |
| Large | 184.8 MB | 26.0 MB | 14.0% | 6.10 s | 1.12 s | 2.89 s | 0.44 s |
| Medium | 54.5 MB | 7.2 MB | 13.2% | 1.69 s | 0.64 s | 0.84 s | 0.31 s |
| Medium | 31.7 MB | 4.3 MB | 13.5% | 0.99 s | 0.57 s | 0.53 s | 0.28 s |

Full set of 159 distinct demos, compressed with 16 threads:

| | Total |
|---|---|
| Before | 6.08 GB |
| After | 0.89 GB |
| Ratio | 14.6% (85.4% saved) |

## How it works

General-purpose compressors see a demo as opaque bytes. dkca parses it instead: records, network messages, string tables, and entity updates down to each networked property, using the send tables stored in the demo itself.

- **Prediction.** Each property value is predicted from its own history: last value, linear step, and related fields. Only the difference is coded.
- **Modeling.** Every decision (does the value repeat, which property changes next, how large is the difference) is coded with an adaptive binary range coder. Contexts come from the demo structure, so related decisions share statistics.
- **Fallback.** Anything the parser does not understand is coded as plain bits, so any input round-trips exactly.
- **Threads.** The file is split into independent chunks of about 16 MB that compress and decompress in parallel. Chunk boundaries do not depend on the thread count, so the output is the same for any `-t`.
- **Integrity.** A CRC per chunk is checked on decode.
