//! Reading Lean source as text, where Lean itself does not say what is needed.
use std::{collections::BTreeSet, ops::Range};

/// A folder that is not text of the project: a hidden one, or a copy of these tools (gln publishes one in `tools/`; as `tools` in `export/src/git.rs`).
pub fn apart(at: &str) -> bool {
    at.trim_end_matches('/').rsplit('/').next().is_some_and(|n| n.starts_with('.')) || ["auto", "export"].iter().all(|t| std::fs::exists(format!("{at}/{t}/build.sh")).unwrap_or(false))
}

/// The text with comments and strings replaced by spaces: every byte and every line stays where it is.
pub fn blank(text: &str) -> String {
    blanked(text, true)
}

/// Comments as spaces, and if asked for strings too; every place stays.
pub fn blanked(text: &str, strings: bool) -> String {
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
        if strings || b[i] != b'"' {
            out[i..end].iter_mut().filter(|c| **c != b'\n').for_each(|c| *c = b' ');
        }
        i = end.max(i + 1);
    }
    String::from_utf8(out).expect("whole characters are replaced")
}

pub fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The words (letters, digits, `_`) of a text with their places.
pub fn words(text: &str) -> impl Iterator<Item = (usize, &str)> {
    text.split(|c| !is_word(c)).filter(|w| !w.is_empty()).map(|w| (w.as_ptr() as usize - text.as_ptr() as usize, w))
}

pub fn starts_with_word(text: &str, options: &[&str]) -> bool {
    options.iter().any(|o| text.strip_prefix(o).is_some_and(|r| !r.starts_with(is_word)))
}

/// The names in a text, also those with dots.
pub fn tokens(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| c.is_whitespace() || "()[]{}⟨⟩⦃⦄,;:|@←↑\"`+*/=<>^&∘·$#~\\-".contains(c)).filter(|t| !t.is_empty())
}

/// `a.b.c`, `a.b`, `a`.
pub fn prefixes(name: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(name), |n| n.rsplit_once('.').map(|x| x.0))
}

/// Is `short` the name, or its end after a dot?
pub fn ends(name: &str, short: &str) -> bool {
    name.strip_suffix(short).is_some_and(|r| r.is_empty() || r.ends_with('.'))
}

/// A private name without `_private.MODULE.0.`
pub fn public(name: &str) -> &str {
    if name.starts_with("_private.") { name.split_once(".0.").map_or(name, |x| x.1) } else { name }
}

/// Where a declaration begins together with the `open ... in` and the comment lines directly above it.
pub fn with_prefix(text: &str, mut a: usize) -> usize {
    // the last two: gln's own
    const COMMANDS: [&str; 10] = ["set_option", "open", "omit", "include", "variable", "unseal", "attribute", "universe", "p2m_open", "p2m_open_scoped"];
    let line_start = |i: usize| text[..i].rfind('\n').map_or(0, |n| n + 1);
    if text[line_start(a)..a].trim().is_empty() {
        a = line_start(a);
    }
    'more: loop {
        let above = text[..a].trim_end();
        if above.strip_suffix("in").is_some_and(|r| r.ends_with(char::is_whitespace)) {
            let mut s = line_start(above.len());
            loop {
                let line = &text[s..above.len()];
                if starts_with_word(line.trim_start(), &COMMANDS) {
                    a = s;
                    continue 'more;
                }
                if s == 0 || !line.starts_with([' ', '\t']) {
                    break; // not the second line of a command
                }
                s = line_start(s - 1);
            }
        }
        if text[..a].ends_with('\n') {
            let s = line_start(a - 1);
            if text[s..a].trim_start().starts_with("--") {
                a = s;
                continue;
            }
        }
        return a;
    }
}

/// The end of a declaration with the rest of its line and the blank lines after it.
pub fn with_blank_lines(text: &str, e: usize) -> usize {
    let space = text[e..].find(|c| !" \t\n".contains(c)).unwrap_or(text.len() - e);
    text[e..e + space].rfind('\n').map_or(e, |n| e + n + 1)
}

/// The names in every `attribute [-simp] a b` of a text without comments, also over several lines.
pub fn minus_words(code: &str) -> Vec<Range<usize>> {
    let mut out = vec![];
    for (at, _) in code.match_indices("attribute [-") {
        let Some(from) = code[at..].find(']').map(|i| at + i + 1) else { continue };
        // to the next line that begins without a space, or to `in`
        let to = code[from..].match_indices('\n').map(|(i, _)| from + i).find(|&i| !code[i + 1..].starts_with([' ', '\t'])).unwrap_or(code.len());
        let names = code[from..to].split_whitespace().take_while(|w| *w != "in").map(|w| w.as_ptr() as usize - code.as_ptr() as usize..w.as_ptr() as usize - code.as_ptr() as usize + w.len());
        out.extend(names);
    }
    out
}

/// Every `p2m_export "NS" "a b"`: NS and the places of the words.
pub fn exported(text: &str) -> Vec<(&str, Vec<Range<usize>>)> {
    let one = |i: usize| {
        let mut quoted = text[i..].lines().next()?.split('"');
        let (ns, list) = (quoted.nth(1)?, quoted.nth(1)?);
        let at = |w: &str| w.as_ptr() as usize - text.as_ptr() as usize;
        Some((ns, list.split_whitespace().map(|w| at(w)..at(w) + w.len()).collect()))
    };
    text.match_indices("p2m_export \"").filter_map(|(i, _)| one(i)).collect()
}

/// Every line `p2m_alias "A" "B"`: B and the place of the line. A second name for B; without B it is skipped in silence.
pub fn aliased(text: &str) -> Vec<(&str, Range<usize>)> {
    let mut at = 0;
    let mut out = vec![];
    for line in text.split_inclusive('\n') {
        if let Some(name) = line.trim_start().strip_prefix("p2m_alias \"").and_then(|r| r.split('"').nth(2)) {
            out.push((name, at..at + line.len()));
        }
        at += line.len();
    }
    out
}

/// What is left when declarations and words are gone: `attribute [-simp]` and `p2m_export "NS"` without a name go, and a section or namespace that
/// holds only settings (`variable`, `open`, ...); a namespace that some `open` names stays, for its name.
pub fn without_hollow(text: &str, opened: &BTreeSet<String>) -> String {
    const SETTINGS: [&str; 9] = ["variable", "open", "set_option", "universe", "include", "omit", "p2m_open", "p2m_open_scoped", "p2m_reactivate"];
    let bare = |l: &str| l.trim().strip_prefix("attribute [-").and_then(|r| r.split_once(']')).is_some_and(|r| matches!(r.1.trim(), "" | "in"))
        || l.trim().strip_prefix("p2m_export \"").and_then(|r| r.split_once('"')).is_some_and(|r| r.1.trim() == "\"\"");
    let next = |l: Option<&&str>| l.is_none_or(|l| !l.starts_with([' ', '\t']) || l.trim().is_empty());
    let trimmed: String = text.split_inclusive('\n').map(|l| {
        match l.trim_start().starts_with("p2m_export \"").then(|| l.rsplit_once("\" \"")).flatten() {
            Some((ns, words)) if words.starts_with(' ') => // the space of a first name that went
                format!("{ns}\" \"{}", words.trim_start()),
            _ => l.to_string(),
        }
    }).collect();
    let mut lines: Vec<&str> = trimmed.split_inclusive('\n').collect();
    for i in (0..lines.len()).rev() {
        if bare(lines[i]) && next(lines.get(i + 1)) {
            lines.remove(i);
        }
    }
    loop {
        let (code, mut open, mut cut) = (blank(&lines.concat()), Vec::<(usize, &str, &str, bool)>::new(), Vec::<(usize, usize)>::new());
        for (i, line) in code.lines().enumerate() {
            let l = line.trim();
            let end = l.strip_prefix("end").filter(|r| !r.starts_with(is_word) && !r.trim().contains(' ')).map(str::trim);
            if let Some((kind, name)) = opener(line) {
                open.push((i, kind, name, true));
            } else if let Some(name) = end {
                match open.pop() {
                    Some((from, kind, n, hollow)) if n == name => {
                        if hollow && (kind == "section" || !opened.contains(name.rsplit('.').next().unwrap_or(name))) {
                            cut.push((from, i));
                        } else {
                            open.iter_mut().for_each(|o| o.3 = false);
                        }
                    }
                    _ => open.clear(),
                }
            } else if !(l.is_empty()
                || line.starts_with([' ', '\t']) && !starts_with_word(l, &["theorem", "lemma", "def", "instance", "p2m_export"])
                || (starts_with_word(l, &SETTINGS) || l.starts_with("attribute [-") || l.starts_with("attribute [local ")) && !l.ends_with(" in"))
            {
                open.iter_mut().for_each(|o| o.3 = false);
            }
        }
        if cut.is_empty() {
            return lines.concat();
        }
        let all: Vec<&str> = code.lines().collect();
        let outer: Vec<_> = cut.iter().copied().filter(|x| !cut.iter().any(|y| y.0 < x.0 && x.1 < y.1)).map(|(from, to)| (before_prefixes(&all, from, &SETTINGS), to)).collect();
        for (from, to) in outer.into_iter().rev() {
            let blank_above = from == 0 || lines[from - 1].trim().is_empty();
            let after = if blank_above { (to + 1..lines.len()).find(|&k| !lines[k].trim().is_empty()).unwrap_or(lines.len()) } else { to + 1 };
            lines.drain(from..after);
        }
    }
}

/// `open A in` in front of a command belongs to it: the first line of the `.. in` chain that ends before `at`. Without it, Lean reads the
/// prefix with the next command, and an `end NAME` there is refused.
fn before_prefixes(code: &[&str], mut at: usize, settings: &[&str]) -> usize {
    while let Some(k) = (0..at).rev().find(|&k| !code[k].trim().is_empty()) {
        let first = |k: usize| starts_with_word(code[k].trim(), settings) || code[k].trim_start().starts_with("attribute [");
        let Some(from) = code[k].trim_end().ends_with(" in").then(|| (0..=k).rev().find(|&i| first(i) || !code[i].starts_with([' ', '\t']))).flatten() else { break };
        if !first(from) {
            break;
        }
        at = from;
    }
    at
}

/// Where the section or namespace around a place ends: until there an `open` at this place is in force. The place itself if the text
/// is not understood. `code`: without comments.
pub fn scope_end(code: &str, place: usize) -> usize {
    let (mut at, mut depth) = (0, 0usize);
    for line in code.split_inclusive('\n') {
        let l = line.trim();
        if at >= place {
            if opener(line).is_some() || l == "mutual" {
                depth += 1;
            } else if starts_with_word(l, &["end"]) && line.starts_with("end") {
                if depth == 0 {
                    return at;
                }
                depth -= 1;
            }
        }
        at += line.len();
    }
    if depth == 0 { code.len() } else { place }
}

/// `section X` or `namespace X`: the word and the name.
pub fn opener(line: &str) -> Option<(&str, &str)> {
    let mut l = line.trim();
    while let Some(r) = ["@[expose]", "public ", "noncomputable ", "meta "].iter().find_map(|p| l.strip_prefix(p)) {
        l = r.trim_start();
    }
    let mut w = l.split_whitespace();
    let (kind, name) = (w.next()?, w.next().unwrap_or(""));
    (matches!(kind, "section" | "namespace") && w.next().is_none()).then_some((kind, name))
}

/// The names that Lean writes without quotes: the meanings of an ambiguous term (before the term itself, which many share), and what follows
/// one of these words. A name in the goal is none.
pub fn bare(text: &str) -> Vec<&str> {
    const BEFORE: [&str; 6] = ["termination for", "nknown constant", "nknown identifier", "nvalid field", "does not contain", "mbiguous term"];
    let first = |t: &str, s: &str| -> usize { s.find(t).map_or(s.len(), |i| i + t.len()) };
    let name = |s: &str| -> usize { s.find(char::is_whitespace).unwrap_or(s.len()) };
    let mut out = vec![];
    if text.contains("mbiguous") {
        let list = text[first("nterpretations:", text)..].trim_start_matches(':');
        out.extend(list.lines().filter(|l| l.contains(" : ")).map(str::trim_start).map(|l| &l[..name(l)]));
        out.retain(|n| !n.starts_with("_root_."));
    }
    for w in BEFORE {
        let rest = text[first(w, text)..].trim_start();
        out.push(rest[..name(rest)].trim_end_matches([':', ',', '.']));
    }
    out.retain(|n| !n.is_empty() && !n.starts_with(['`', '\'']));
    out
}

/// Removes sections and namespaces with nothing in them; a namespace that some `open` names stays. None: there are none.
pub fn without_empty(text: &str, opened: &BTreeSet<String>) -> Option<String> {
    let mut lines: Vec<&str> = text.split_inclusive('\n').collect();
    let mut changed = false;
    while let Some((i, j)) = (0..lines.len()).find_map(|i| {
        let (kind, name) = opener(lines[i])?;
        let j = (i + 1..lines.len()).find(|&j| !lines[j].trim().is_empty())?;
        let end = lines[j].trim().strip_prefix("end")?;
        let close = end.trim() == name && (name.is_empty() || end.starts_with([' ', '\t']));
        (close && (kind == "section" || !opened.contains(name.rsplit('.').next()?))).then_some((i, j))
    }) {
        let after = (j + 1..lines.len()).find(|&k| !lines[k].trim().is_empty()).unwrap_or(lines.len());
        lines.drain(i..after);
        changed = true;
    }
    changed.then(|| lines.concat())
}
/// The pieces between quotation marks within a line. A prime behind a letter (`T'`) opens none, and one in front of a letter closes none.
pub fn quoted(text: &str) -> Vec<&str> {
    let (mut out, mut from, mut before) = (vec![], None::<(usize, char)>, ' ');
    for (i, c) in text.char_indices() {
        match from {
            Some((at, end)) if c == end && (c != '\'' || !text[i + 1..].starts_with(|n: char| is_word(n) || n == '\'')) => {
                out.extend(Some(&text[at..i]).filter(|q| !q.is_empty()));
                from = None;
            }
            Some(_) if c == '\n' => from = None,
            None if c == '`' || c == '‘' || c == '\'' && !is_word(before) && before != '\'' => from = Some((i + c.len_utf8(), if c == '‘' { '’' } else { c })),
            _ => {}
        }
        before = c;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_without_quotes() {
        assert_eq!(bare("Ambiguous term ge_ge\nPossible interpretations: \n  _root_.ge_ge ↑a : ∃ c, c\n  \n  Direct.ge_ge : ∀ x"), ["Direct.ge_ge", "ge_ge"]);
        assert_eq!(bare("fail to show termination for\n  A.b\nwith errors"), ["A.b"]);
        assert_eq!(bare("Unknown constant `A.b`"), Vec::<&str>::new());
        assert_eq!(bare("unsolved goals\nx : A.b"), Vec::<&str>::new());
    }
}

#[cfg(test)]
mod prefix_test {
    use super::without_hollow;

    #[test]
    fn a_hollow_section_goes_with_its_prefixes() {
        let none = Default::default();
        for (old, new) in [
            // JordanSemisimpleEndomorphisms.lean, 31 Dec 2026
            ("namespace A.B\n\nopen P in\nsection\nvariable (n)\nend\nend A.B\ntheorem x : a := b\n", "theorem x : a := b\n"),
            ("namespace A\ntheorem y : a := b\n\nset_option o false\nopen P in\nsection\nend\nend A\n", "namespace A\ntheorem y : a := b\n\nset_option o false\nend A\n"),
            ("def z := 1\n\nvariable (n)\n  (m) in\nopen Q in\n\nsection\nend\n", "def z := 1\n\n"),
            // right as it stands
            ("open P in\nsection\ntheorem x : a := b\nend\n", "open P in\nsection\ntheorem x : a := b\nend\n"),
            ("open P in\ntheorem x : a := b\nsection\nend\n", "open P in\ntheorem x : a := b\n"),
            ("theorem x : a := by\n  open P in\n  simp\nsection\nend\n", "theorem x : a := by\n  open P in\n  simp\n"),
        ] {
            assert_eq!(without_hollow(old, &none), new);
        }
    }
}
