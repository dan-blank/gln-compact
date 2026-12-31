//! The compressed export as lines in order: `zstd` in its own process, one thread that cuts at line ends, some that parse.
use crate::Res;
use crate::line::{Line, parse};
use std::io::Read;
use std::process::{Command, Stdio};
use std::sync::mpsc::sync_channel;

const CHUNK: usize = 8 << 20;
const PARSERS: usize = 3;

type Parsed = Result<Vec<Line>, String>;

fn parse_chunk(first: u64, text: &[u8]) -> Parsed {
    let lines = text.strip_suffix(b"\n").unwrap_or(text).split(|&c| c == b'\n');
    (first..).zip(lines).map(|(number, line)| parse(line).map_err(|e| format!("line {number}: {e}"))).collect()
}

/// Calls `take` with every line and gives their number. `head`: the file may break off; the last, broken line is left out.
pub fn read(zst: &str, head: bool, take: &mut dyn FnMut(Line) -> Res) -> Res<u64> {
    let mut child = Command::new("zstd").args(["-dcq", "--long=31", zst]).stdout(Stdio::piped()).stderr(if head { Stdio::null() } else { Stdio::inherit() }).spawn()?;
    let mut text = child.stdout.take().ok_or("no stdout")?;
    let lines = std::thread::scope(|scope| -> Res<u64> {
        let (mut inputs, mut outputs) = (vec![], vec![]);
        for _ in 0..PARSERS {
            let (input, chunks) = sync_channel::<(u64, Vec<u8>)>(2);
            let (parsed, output) = sync_channel::<Parsed>(2);
            scope.spawn(move || chunks.into_iter().map(|(first, text)| parse_chunk(first, &text)).try_for_each(|p| parsed.send(p)));
            inputs.push(input);
            outputs.push(output);
        }
        let cutter = scope.spawn(move || -> Result<(), String> {
            let (mut rest, mut number) = (vec![], 1);
            for input in inputs.iter().cycle() {
                let mut chunk = std::mem::take(&mut rest);
                let end = loop {
                    let got = (&mut text).take(CHUNK as u64).read_to_end(&mut chunk).map_err(|e| e.to_string())?;
                    match chunk.iter().rposition(|&c| c == b'\n') {
                        Some(i) => break i + 1,
                        None if got == 0 => break 0,
                        None => {}
                    }
                };
                rest = chunk.split_off(end);
                if chunk.is_empty() {
                    return if rest.is_empty() || head { Ok(()) } else { Err(format!("line {number} breaks off")) };
                }
                let lines = chunk.iter().filter(|&&c| c == b'\n').count() as u64;
                if input.send((number, chunk)).is_err() {
                    return Ok(()); // the reader stopped with an error of its own
                }
                number += lines;
            }
            Ok(())
        });
        let mut done = 0;
        for output in outputs.iter().cycle() {
            let Ok(parsed) = output.recv() else { break };
            for line in parsed? {
                done += 1;
                take(line).map_err(|e| format!("line {done}: {e}"))?;
            }
        }
        drop(outputs);
        cutter.join().map_err(|_| "the reading thread panicked")??;
        Ok(done)
    })?;
    let status = child.wait()?;
    if status.success() || head { Ok(lines) } else { Err(format!("zstd: {status}").into()) }
}
