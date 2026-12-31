//! `cover`: a call of the special theorem written as one of the general theorem. Cover.lean gives the term once for all calls, with `cover3x`
//! for argument 3 and `coverGx` for the general theorem; here the arguments that a call writes are put into it. Only text, no Lean.
use crate::text::is_word;

/// Words before a place where an application needs no brackets.
const FREE: [&str; 17] = ["exact", "refine", "apply", "by", "from", "using", "fun", "have", "show", "then", "else", "only", "at", "rw", "simp", "simpa", "return"];
/// What `[..]` after one of these holds is a list of theorems: a hole in it stands for anything.
const LISTS: [&str; 9] = ["rw", "rwa", "simp", "simpa", "simp_rw", "only", "erw", "simp_all", "nth_rw"];
const STOP: [&str; 18] = ["by", "fun", "at", "with", "using", "from", "then", "else", "do", "in", "where", "have", "let", "show", "if", "match", "calc", "λ"];

/// The arguments written behind `from`, at most `most`: words, numbers, holes and brackets; on a lower line only where it stands further right.
fn atoms(code: &str, from: usize, most: usize) -> Vec<(usize, usize)> {
    let line = code[..from].rfind('\n').map_or(0, |n| n + 1);
    let column = code[line..].chars().take_while(|c| matches!(c, ' ' | '·' | '|')).count();
    let (mut at, mut out) = (from, vec![]);
    while out.len() < most {
        let rest = &code[at..];
        let start = at + rest.len() - rest.trim_start().len();
        let gap = &code[at..start];
        if gap.is_empty() || gap.rfind('\n').is_some_and(|n| gap.len() - n - 1 <= column) {
            break;
        }
        let Some(end) = atom(code, start) else { break };
        if STOP.contains(&&code[start..end]) {
            break;
        }
        out.push((start, end));
        at = end;
    }
    out
}

fn atom(code: &str, start: usize) -> Option<usize> {
    let (mut depth, mut end) = (0, None);
    for (i, c) in code[start..].char_indices() {
        match c {
            '(' | '⟨' | '{' if depth > 0 || i == 0 => depth += 1,
            '‹' if i == 0 => depth += 1,
            '[' if depth > 0 => depth += 1,
            '‹' => depth += 1,
            ')' | '⟩' | ']' | '}' | '›' if depth > 0 => depth -= 1,
            _ if depth > 0 => {}
            _ if is_word(c) || c == '.' || i == 0 && matches!(c, '?' | '@') || i > 0 && matches!(c, '\'' | '!' | '?') => {}
            _ => break,
        }
        end = Some(start + i + c.len_utf8());
    }
    end.filter(|e| depth == 0 && !matches!(&code[start..*e], "." | "?" | "@"))
}

/// Where the names in `(x := ..)` stand, in the call whose name ends at `from`; behind `.{u, v}`, too.
pub fn named(code: &str, from: usize) -> Vec<usize> {
    let from = if code[from..].starts_with(".{") { from + code[from..].find('}').map_or(0, |i| i + 1) } else { from };
    atoms(code, from, usize::MAX).into_iter().filter(|a| code[a.0..].starts_with('(')).filter_map(|(a, b)| {
        let at = a + 1 + code[a + 1..b].len() - code[a + 1..b].trim_start().len();
        let end = at + code[at..b].find(|c: char| !is_word(c) && c != '\'').unwrap_or(0);
        (end > at && code[end..b].trim_start().starts_with(":=")).then_some(at)
    }).collect()
}

/// Is the word at `at` an item of a list for `rw` or `simp`?
fn listed(code: &str, at: usize) -> bool {
    if !code[..at].trim_end().ends_with(['[', ',', '←']) {
        return false;
    }
    let mut depth = 0;
    let open = code[..at].char_indices().rev().take(4000).find(|(_, c)| match c {
        ']' | ')' | '⟩' => { depth += 1; false }
        '[' | '(' | '⟨' if depth > 0 => { depth -= 1; false }
        c => matches!(c, '[' | '(' | '⟨'),
    });
    open.is_some_and(|(i, c)| c == '[' && LISTS.contains(&code[..i].trim_end().rsplit(|c| !is_word(c)).next().unwrap_or("")))
}

/// `cover3x` -> 3, with the text before each.
fn split(term: &str) -> (Vec<(&str, usize)>, &str) {
    let (mut out, mut rest) = (vec![], term);
    while let Some((at, end, k)) = rest.match_indices("cover").find_map(|(i, _)| { let d = rest[i + 5..].find('x')?; Some((i, i + 6 + d, rest[i + 5..i + 5 + d].parse().ok()?)) }) {
        out.push((&rest[..at], k));
        rest = &rest[end..];
    }
    (out, rest)
}

/// What changes at a call whose name stands at `name` (bytes), beside the name: (from, to, new text). `explicit`: which arguments of the
/// special theorem a call writes, in order.
pub fn call(code: &str, name: (usize, usize), term: &str, explicit: &[usize]) -> Result<Vec<(usize, usize, String)>, String> {
    let (front, rest) = term.split_once("coverGx").ok_or("no `coverGx`")?;
    let (mut front, mut rest) = (front.to_string(), rest.to_string());
    let own = (0..explicit.len()).map(|k| format!("cover{}x", explicit[k])).collect::<Vec<_>>();
    let named = |a: &(usize, usize)| { let t = &code[a.0..a.1]; t.starts_with('(') && t.split_once(":=").is_some_and(|x| x.0[1..].trim().chars().all(|c| is_word(c) || c == '\'')) };
    if atoms(code, name.1, usize::MAX).iter().any(named) {
        return Err("a call writes `(x := ...)`".into()); // the general one can have another name for it, or none
    }
    if front.is_empty() && rest == own.iter().map(|o| format!(" {o}")).collect::<String>() {
        return Ok(vec![]); // the same arguments, however many are written
    }
    if code[..name.0].ends_with('@') {
        return Err("a call with `@` and other arguments".into());
    }
    let given = atoms(code, name.1, explicit.len());
    let mut left = explicit.len();
    while left > given.len() && front.is_empty() && rest.ends_with(&format!(" {}", own[left - 1])) && rest.matches(&own[left - 1]).count() == 1 {
        rest.truncate(rest.len() - own[left - 1].len() - 1);
        left -= 1;
    }
    if left > given.len() {
        if !listed(code, name.0) {
            return Err("the theorem is passed on as a function".into());
        }
        own[given.len()..left].iter().for_each(|o| rest = rest.replace(o, "_"));
    }
    let last = given.last().map_or(name.1, |a| a.1);
    let before = code[..name.0].trim_end();
    let word = before.rsplit(|c| !is_word(c)).next().unwrap_or("");
    let alone = before.is_empty() || before.ends_with(['(', '⟨', ',', '[', '←', '=', ':', '|', ';', '>', '·']) || FREE.contains(&word);
    if given.is_empty() && !(front.is_empty() && rest.is_empty()) && (code[name.1..].starts_with('.') || !alone) {
        front.insert(0, '(');
        rest.push(')');
    }
    let (parts, end) = split(&rest);
    let which = parts.iter().map(|p| explicit.iter().position(|e| *e == p.1)).collect::<Option<Vec<_>>>().ok_or("a call would have to name an argument that it leaves out now")?;
    let mut out = if front.is_empty() { vec![] } else { vec![(name.0, name.0, front)] };
    if which.windows(2).all(|w| w[0] < w[1]) {
        // piece by piece, so that a changed call inside an argument stays a change of its own
        let mut at = name.1;
        let mut put = |from: usize, to: usize, new: &str| if !(new == " " && from < to && code[from..to].trim().is_empty()) && code[from..to] != *new { out.push((from, to, new.to_string())) };
        for (p, k) in parts.iter().zip(&which) {
            put(at, given[*k].0, p.0);
            at = given[*k].1;
        }
        put(at, last, end);
    } else {
        let new = parts.iter().zip(&which).map(|(p, k)| format!("{}{}", p.0, &code[given[*k].0..given[*k].1])).collect::<String>() + end;
        out.push((name.1, last, new));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn new(code: &str, term: &str, explicit: &[usize]) -> Result<String, String> {
        let at = code.find("old").unwrap();
        let mut edits = call(code, (at, at + 3), term, explicit)?;
        edits.push((at, at + 3, "new".into()));
        edits.sort_by_key(|e| (e.0, e.0 != e.1));
        let mut text = code.to_string();
        edits.iter().rev().for_each(|e| text.replace_range(e.0..e.1, &e.2));
        Ok(text)
    }

    #[test]
    fn calls() {
        let ok = |code, term, explicit: &[usize], want: &str| assert_eq!(new(code, term, explicit).as_deref(), Ok(want), "{code}");
        ok("exact old (n * 2)", "coverGx cover0x _ (by omega)", &[0], "exact new (n * 2) _ (by omega)");
        ok("⟨old n 4\n    (by omega) h, x⟩", "coverGx cover0x cover1x cover3x", &[0, 1, 2, 3], "⟨new n 4 h, x⟩");
        ok("old a b h.symm", "coverGx cover1x cover0x cover2x", &[0, 1, 2], "new b a h.symm");
        ok("exact old\n  rfl", "coverGx cover0x cover1x", &[0, 1], "exact new\n  rfl");
        ok("rw [h, old]", "coverGx (cover0x + 1) _", &[0], "rw [h, new (_ + 1) _]");
        ok("f old x", "coverGx _", &[], "f (new _) x");
        ok("exact old.symm", "coverGx _", &[], "exact (new _).symm");
        ok("exact old n h", "(coverGx cover0x).mp cover1x", &[0, 1], "exact (new n).mp h");
        ok("map old xs", "coverGx cover1x", &[1], "map new xs");
        ok("rw [e, old h1 h' hx hy]", "coverGx cover2x cover3x", &[0, 1, 2, 3], "rw [e, new hx hy]");
        ok("(old l C').ne_zero", "(coverGx cover0x cover1x).1", &[0, 1], "((new l C').1).ne_zero");
        assert!(new("f (old (k := (n : Int)) (by simp))", "coverGx cover2x", &[2]).unwrap_err().contains(":="));
        assert!(new("exact ⟨rfl, old⟩", "coverGx cover0x _", &[0]).unwrap_err().contains("as a function"));
        assert!(new("old (n := 3) h", "coverGx cover1x", &[0, 1]).unwrap_err().contains(":="));
        assert!(new("old h", "coverGx cover0x cover1x", &[1]).unwrap_err().contains("leaves out"));
    }
}
