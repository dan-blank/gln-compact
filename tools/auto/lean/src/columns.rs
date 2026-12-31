//! What a profile asks about an edit, answered from the text alone, before anything is compiled.
use crate::{kinds::Kind, text::*};
use auto_general::{Res, edit::Edit, rounds::Run, settings::Settings};
use std::{collections::BTreeMap, ops::Range};

/// From this many lines on a proof is long.
const LONG: usize = 100;

/// Does a declaration, or something else that stands by itself, begin with this line?
fn begins(line: &str) -> bool {
    !line.starts_with([' ', '\t', '\n', '\r', '}', ')', ']', '|', '⟩']) && !starts_with_word(line, &["by", "where", "termination_by", "decreasing_by"])
}

/// `settings::TEXT` of whole declarations; `code` is without comments. The proof begins at the first `:=` outside brackets, or at a line with `|`.
pub fn columns(code: &str) -> [f64; 5] {
    let (mut out, mut lines) = ([0.; 5], vec![]);
    let mut close = |lines: &mut Vec<&str>| {
        let starts = lines.iter().any(|l| words(l).any(|w| ["theorem", "lemma", "def", "instance", "abbrev"].contains(&w.1)));
        let mut depth = 0;
        let proof = lines.iter().position(|l| l.trim_start().starts_with("| ") || l.char_indices().any(|(i, c)| {
            depth += matches!(c, '(' | '[' | '{' | '⟨') as i32 - matches!(c, ')' | ']' | '}' | '⟩') as i32;
            depth == 0 && l[i..].starts_with(":=")
        }));
        if let Some(k) = proof.filter(|_| starts) {
            let long = lines.len() - k;
            out[1] += (k + 1) as f64;
            out[2] += (long > LONG) as u8 as f64;
            out[3] = f64::max(out[3], long as f64);
        }
        out[0] += lines.len() as f64;
        // `attribute [local instance] x` declares nothing
        out[4] += lines.iter().any(|l| !l.starts_with("attribute") && words(l).any(|w| ["theorem", "lemma", "def", "instance", "abbrev", "structure", "inductive", "class"].contains(&w.1))) as u8 as f64;
        lines.clear();
    };
    for l in code.lines().filter(|l| !l.trim().is_empty()) {
        // attributes and `open ... in` belong to what follows
        if begins(l) && !lines.iter().all(|l: &&str| l.starts_with('@') || l.trim_end().ends_with(" in")) {
            close(&mut lines);
        }
        lines.push(l);
    }
    close(&mut lines);
    out
}

/// The declarations around a place, whole.
fn around(code: &str, r: Range<usize>) -> Range<usize> {
    let line = |at: usize| code[..at].rfind('\n').map_or(0, |i| i + 1);
    let (mut a, mut b) = (line(r.start), if r.end > r.start && code[..r.end].ends_with('\n') { r.end } else { code[r.end..].find('\n').map_or(code.len(), |i| r.end + i + 1) });
    while a > 0 && !code[a..].lines().next().is_some_and(|l| !l.is_empty() && begins(l)) {
        a = line(a - 1);
    }
    while b < code.len() && !code[b..].lines().next().is_some_and(|l| !l.is_empty() && begins(l)) {
        b = code[b..].find('\n').map_or(code.len(), |i| b + i + 1);
    }
    a..b
}

/// These edits together.
fn change(edits: &[&Edit], texts: &BTreeMap<String, (String, String)>) -> ([f64; 5], [f64; 5]) {
    let mut places: Vec<_> = edits.iter().flat_map(|e| &e.also).map(|p| (p.file.as_str(), p.start, p.end, p.put.as_str())).collect();
    places.extend(edits.iter().map(|e| (e.file.as_str(), e.start, e.end, e.put.as_str())));
    places.sort_by_key(|p| (p.0, p.1, std::cmp::Reverse(p.2)));
    let mut parts: Vec<(&str, Range<usize>, Vec<(usize, usize, &str)>)> = vec![];
    for (file, a, b, put) in places {
        let r = around(&texts[file].1, a..b);
        match parts.last_mut() {
            Some((f, _, inside)) if *f == file && inside.last().is_some_and(|l| a < l.1) => {} // inside a larger one
            Some((f, q, inside)) if *f == file && r.start < q.end => {
                q.end = q.end.max(r.end);
                inside.push((a, b, put));
            }
            _ => parts.push((file, r, vec![(a, b, put)])),
        }
    }
    let (mut before, mut after) = ([0.; 5], [0.; 5]);
    for (file, r, inside) in parts {
        let (text, code) = &texts[file];
        let mut new = text[r.clone()].to_string();
        inside.iter().rev().for_each(|(a, b, put)| new.replace_range(a - r.start..b - r.start, put));
        for (sum, one) in [(&mut before, columns(&code[r])), (&mut after, columns(&blank(&new)))] {
            (0..5).for_each(|k| sum[k] = if k == 3 { f64::max(sum[k], one[k]) } else { sum[k] + one[k] });
        }
    }
    (before, after)
}

/// The edits that the profile does not want, and why. The limits are for all that goes back together: an edit that is too dear alone stays if it is
/// worth its price with those that cannot stay without it.
pub fn unwanted(run: &Run, kind: Kind, settings: &Settings, read: impl Fn(&str) -> Res<String>) -> Res<Vec<(usize, String)>> {
    let mut out = vec![];
    let mut texts = BTreeMap::<String, (String, String)>::new();
    let load = |e: &'_ Edit, texts: &mut BTreeMap<String, (String, String)>| -> Res {
        for file in std::iter::once(&e.file).chain(e.also.iter().map(|p| &p.file)) {
            if !texts.contains_key(file) {
                let text = read(file)?;
                texts.insert(file.clone(), (text.clone(), blank(&text)));
            }
        }
        Ok(())
    };
    let (a_move, active) = (kind.a_move(), run.active(&[]));
    for i in active {
        let e = &run.edits[i];
        load(e, &mut texts)?;
        if a_move == "delete" && settings.used("public") && !words(&texts[e.file.as_str()].1[e.start..e.end]).any(|w| w.1 == "private") {
            out.push((i, format!("public, and the profile `{}` counts that as used", settings.name)));
            continue;
        }
        let refuses = |edits: &[&Edit], texts: &_| {
            let (before, after) = change(edits, texts);
            settings.refuses(before, after, !matches!(a_move, "delete" | "merge"))
        };
        let mut why = refuses(&[e], &texts);
        if why.is_some() && !e.needs.is_empty() {
            let all: Vec<_> = run.with_needs(&[i]).into_iter().map(|j| &run.edits[j]).collect();
            for e in &all {
                load(e, &mut texts)?;
            }
            why = refuses(&all, &texts);
        }
        out.extend(why.map(|why| (i, why)));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_columns() {
        let long = format!("theorem a (n : Nat := 2)\n    : n = n := by\n{}\n@[simp]\ntheorem b : 1 = 1 := rfl\ndef c : Nat → Nat\n  | 0 => 1\n  | n => n\n", "  skip\n".repeat(120));
        assert_eq!(columns(&long), [127., 6., 1., 121., 3.]);
        let texts = BTreeMap::from([("A".to_string(), (long.clone(), blank(&long)))]);
        let at = long.find("  skip").unwrap();
        let mut e = Edit { file: "A".into(), start: at, end: at + 7 * 50, ..Default::default() };
        assert_eq!(change(&[&e], &texts), ([122., 2., 1., 121., 1.], [72., 2., 0., 71., 1.]));
        // split in two: longer text, no long proof
        e.put = "  exact h\n\ntheorem h : 1 = 1 := by\n".into();
        e.end = e.start;
        let (b, a) = change(&[&Edit { start: at + 7 * 60, end: at + 7 * 60, ..e.clone() }], &texts);
        assert_eq!((b, a), ([122., 2., 1., 121., 1.], [124., 3., 0., 62., 2.]));
        let of = |name: &str| Settings::parse(name, "").unwrap();
        assert!(of("gln").refuses(b, a, false).unwrap().starts_with("code 122 -> 124"));
        // `readable` asks for shorter statements too, and here is one more
        assert!(of("readable").refuses(b, a, false).unwrap().starts_with("statements 2 -> 3"));
        assert!(Settings::parse("readable", "[readable]\nstatements = 3").unwrap().refuses(b, a, false).is_none());
        // nothing better that counts
        assert!(of("readable").refuses([9., 1., 0., 8., 1.], [7., 1., 0., 8., 1.], false).is_some() && of("gln").refuses([9., 1., 0., 8., 1.], [7., 1., 0., 8., 1.], false).is_none());
    }

    #[test]
    fn what_goes_back_together_is_judged_together() {
        // `a` becomes three lines that keep `b` in use; `b` is three lines, and cannot go without that
        let text = "theorem a : 1 = 1 := rfl\n\ntheorem b : 2 = 2 := by\n  skip\n  rfl\n";
        let at = text.find("theorem b").unwrap();
        let dear = Edit { file: "A".into(), id: "a".into(), end: 25, put: "open N\nopen M\nattribute [local instance] x\n".into(), needs: vec!["A\tb".into()], ..Default::default() };
        let good = Edit { file: "A".into(), id: "b".into(), start: at, end: text.len(), ..Default::default() };
        let of = |edits: Vec<Edit>| unwanted(&Run { edits, ..Default::default() }, Kind::parse("dedup").unwrap(), &Settings::parse("gln", "").unwrap(), |_| Ok(text.into())).unwrap();
        assert!(of(vec![dear.clone(), good]).is_empty());
        assert!(of(vec![dear.clone()])[0].1.starts_with("code 1 -> 3"));
        // one line for one declaration that goes: a copy less
        assert!(of(vec![Edit { put: "attribute [local simp] x\n".into(), needs: vec![], ..dear }]).is_empty());
    }
}
