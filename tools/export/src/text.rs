//! Reading Lean source as text. `blank` is copied from `tool/debt/src/text.rs`.

/// The text with comments and strings replaced by spaces: every byte and every line stays where it is.
pub fn blank(text: &str) -> String {
    let (b, mut out, mut i) = (text.as_bytes(), text.as_bytes().to_vec(), 0);
    while i < b.len() {
        let rest = &b[i..];
        let end = if rest.starts_with(b"/-") {
            let (mut depth, mut j) = (1, i + 2);
            while depth > 0 && j < b.len() {
                let step = match &b[j..] {
                    [b'/', b'-', ..] => 1,
                    [b'-', b'/', ..] => -1,
                    _ => 0,
                };
                depth += step;
                j += if step == 0 { 1 } else { 2 };
            }
            j
        } else if rest.starts_with(b"--") {
            i + rest.iter().position(|&c| c == b'\n').unwrap_or(rest.len())
        } else if rest.starts_with(b"'\"'") {
            i + 3
        } else if rest.starts_with(b"'\\\"'") {
            i + 4
        } else if rest[0] == b'"' {
            let mut j = 1;
            while j < rest.len() && rest[j] != b'"' {
                j += if rest[j] == b'\\' { 2 } else { 1 };
            }
            if j < rest.len() { i + j + 1 } else { i }
        } else {
            i
        };
        out[i..end].iter_mut().filter(|c| **c != b'\n').for_each(|c| *c = b' ');
        i = end.max(i + 1);
    }
    String::from_utf8(out).expect("whole characters are replaced")
}
