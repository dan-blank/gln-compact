//! Removing one argument of a `simp` call, as text. A port of `scripts/fix_unused_simp_args.py` of Mathlib
//! (https://github.com/leanprover-community/mathlib4, Apache License 2.0), its functions `find_simp_call`,
//! `split_top_level`, `_bare_name`, `arg_matches` and `remove_arg`; changed: places in bytes, no reading of log files.

/// The brackets around a place, both included.
pub fn find_simp_call(text: &str, at: usize) -> Option<(usize, usize)> {
    let (b, mut depth, mut start) = (text.as_bytes(), 0, at.min(text.len().checked_sub(1)?));
    loop {
        match b[start] {
            b']' => depth += 1,
            b'[' if depth == 0 => break,
            b'[' => depth -= 1,
            _ => {}
        }
        start = start.checked_sub(1)?;
    }
    for (i, c) in b.iter().enumerate().skip(start) {
        match c {
            b'[' => depth += 1,
            b']' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some((start, i + 1));
        }
    }
    None
}

/// The pieces between the commas that stand in no inner bracket.
fn split_top_level(args: &str) -> Vec<(usize, usize)> {
    let (mut out, mut depth, mut start) = (vec![], 0, 0);
    for (i, c) in args.char_indices() {
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            ',' if depth == 0 => {
                out.push((start, i));
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push((start, args.len()));
    out
}

/// Without a leading `←` or `-`; and whether it was `←`.
fn bare_name(s: &str) -> (bool, &str) {
    let s = s.trim();
    (s.starts_with('←'), s.strip_prefix(['←', '-']).unwrap_or(s).trim())
}

/// `list` with its brackets, without the first argument that reads `target`; `← h` becomes `- h`, because Lean's own hint says
/// that the arrow can matter even when the rewriting does not. None: no such argument.
pub fn remove_arg(list: &str, target: &str) -> Option<String> {
    let inner = &list[1..list.len() - 1];
    let items = split_top_level(inner);
    let k = items.iter().position(|&(a, b)| bare_name(&inner[a..b]).1 == bare_name(target).1)?;
    let (a, b) = items[k];
    let item = &inner[a..b];
    if let (true, bare) = bare_name(item) {
        let space = &item[..item.len() - item.trim_start().len()];
        return Some(format!("[{}{space}- {bare}{}]", &inner[..a], &inner[b..]));
    }
    let (from, to) = match k {
        _ if k + 1 < items.len() => (a, items[k + 1].0),
        0 => (a, b),
        _ => (items[k - 1].1, b),
    };
    Some(format!("[{}{}]", &inner[..from], &inner[to..]))
}
