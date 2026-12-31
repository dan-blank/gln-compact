//! Edits as places in the untouched text. The text is always written anew from it and the active edits, so taking an edit
//! back is switching it off, and the order does not matter.
use crate::settings::Cause;
use serde::{Deserialize, Serialize};

/// A piece of a file and what comes there instead.
#[derive(Serialize, Deserialize, Clone, Default, Debug, PartialEq)]
pub struct Place {
    pub file: String,
    pub start: usize,
    pub end: usize,
    pub put: String,
}

#[derive(Serialize, Deserialize, Clone, Default, Debug)]
pub struct Edit {
    pub file: String,
    /// Bytes of the untouched text.
    pub start: usize,
    pub end: usize,
    pub put: String,
    /// What must change with it elsewhere, also in other files. A piece inside a larger one counts only when that is taken back.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub also: Vec<Place>,
    /// What it removes or changes, for people.
    pub names: Vec<String>,
    /// The same without line numbers: under this it is recorded, and known again in a later run.
    pub id: String,
    /// The names of the declaration it stands in, if that stays: only this one can become dearer by it.
    pub within: Vec<String>,
    /// `label`s of edits that must be taken back together with this one: what is put back needs them.
    pub needs: Vec<String>,
    pub lines: usize,
    /// Not empty: what it removes can have been in use without being named, for this reason. Then it can be at fault for
    /// anything below it, and it is counted by itself.
    #[serde(default)]
    pub mark: String,
    /// Such a use leaves no trace at all: the first to suspect when nothing is named.
    #[serde(default)]
    pub quiet: bool,
    /// One of its places was passed over: another change stands there (`apply`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub lost: bool,
    /// The line where it stands in the text written last.
    pub now: usize,
    pub taken_back: Option<Cause>,
}

impl Edit {
    pub fn on(&self) -> bool {
        self.taken_back.is_none()
    }

    /// Its key: the same `id` can stand in several files.
    pub fn label(&self) -> String {
        format!("{}\t{}", self.file, self.id)
    }

    /// A message for the record, with the mark in front.
    pub fn marked(&self, message: &str) -> String {
        if self.mark.is_empty() { message.into() } else { format!("[{}] {message}", self.mark) }
    }
}

/// The untouched text of `file` with those of `edits` that `active` names; sets the `now` of those that stand there.
pub fn apply(file: &str, old: &str, edits: &mut [Edit], active: &[usize]) -> String {
    let own = |i: usize, e: &Edit| (e.file == file).then(|| (e.start, e.end, e.put.clone(), Some(i), i));
    let also = |i: usize, e: &Edit| e.also.iter().filter(|p| p.file == file).map(|p| (p.start, p.end, p.put.clone(), None, i)).collect::<Vec<_>>();
    let mut order: Vec<_> = active.iter().flat_map(|&i| own(i, &edits[i]).into_iter().chain(also(i, &edits[i]))).collect();
    // at the same place: what is put in within a line, then what is changed or taken out, then the lines put above it (see `head`)
    let above = |p: &str| p.ends_with('\n');
    order.sort_by_cached_key(|x| (x.0, x.0 != x.1 || above(&x.2), std::cmp::Reverse(x.1), if x.0 == x.1 && above(&x.2) { x.2.clone() } else { String::new() }));
    let (mut new, mut done, mut line) = (String::with_capacity(old.len()), 0, 1);
    let mut head = None; // a changed piece that stays: where it starts, in the old text and in the new one
    let mut last = (0, 0, String::new());
    for (mut start, end, put, whose, i) in order {
        if let Some((_, to)) = head.as_mut().filter(|h: &&mut (usize, usize)| h.0 == start && start == end) {
            new.insert_str(*to, &put); // a line above it
            *to += put.len();
            line += put.matches('\n').count();
            continue;
        }
        if start < done {
            if end <= done || !put.is_empty() {
                // the same change twice, or text taken out that is gone already: done; anything else is not
                if (start, end, &put) != (last.0, last.1, &last.2) && !(put.is_empty() && end <= done) {
                    edits[i].lost = true;
                }
                continue;
            }
            start = done; // two deletions that share a space
        }
        let between = &old[done..start];
        new += between;
        head = (whose.is_none() && start < end && !put.is_empty()).then_some((start, new.len()));
        new += &put;
        line += between.matches('\n').count();
        if let Some(i) = whose {
            edits[i].now = line;
        }
        line += put.matches('\n').count();
        done = end;
        last = (start, end, put);
    }
    new + &old[done..]
}

/// Sorted by place, without those that overlap an earlier one; and how many those were (a later pass finds them again).
pub fn disjoint(mut edits: Vec<Edit>) -> (Vec<Edit>, usize) {
    edits.sort_by(|a, b| (&a.file, a.start).cmp(&(&b.file, b.start)));
    let (all, mut out) = (edits.len(), Vec::<Edit>::new());
    for e in edits {
        if out.last().is_none_or(|l| l.file != e.file || l.end <= e.start) {
            out.push(e);
        }
    }
    let left = all - out.len();
    (out, left)
}

/// Turns line and column into bytes. A place beyond the end of its line or of the text is the end of it.
pub struct Places<'a> {
    text: &'a str,
    starts: Vec<usize>,
}

impl<'a> Places<'a> {
    pub fn new(text: &'a str) -> Self {
        Places { text, starts: std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect() }
    }

    fn walk(&self, line: usize, column: usize, width: impl Fn(char) -> usize) -> usize {
        let Some(&start) = self.starts.get(line) else { return self.text.len() };
        let mut seen = 0;
        for (i, c) in self.text[start..].char_indices() {
            if seen >= column || c == '\n' {
                return start + i;
            }
            seen += width(c);
        }
        self.text.len()
    }

    /// Lines from 1, columns from 0 in characters.
    pub fn chars(&self, line: usize, column: usize) -> usize {
        self.walk(line.saturating_sub(1), column, |_| 1)
    }

    /// Lines from 0, columns from 0 in units of UTF-16, as editors count.
    pub fn utf16(&self, line: usize, column: usize) -> usize {
        self.walk(line, column, char::len_utf16)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn places_count_characters_not_bytes() {
        let text = "αβ x\n𝔸 ∀y\n";
        let p = Places::new(text);
        assert_eq!(&text[p.chars(1, 3)..], "x\n𝔸 ∀y\n");
        assert_eq!(&text[p.chars(2, 3)..], "y\n");
        assert_eq!(&text[p.utf16(1, 4)..], "y\n"); // 𝔸 is two units
        assert_eq!(p.chars(1, 99), "αβ x".len());
        assert_eq!(p.chars(9, 0), text.len());
    }

    #[test]
    fn edits_are_written_from_the_untouched_text() {
        let old = "∀a\nbb\ncc\ndd\n";
        let at = |s: &str| old.find(s).unwrap();
        let edit = |s: &str, put: &str| Edit { start: at(s), end: at(s) + s.len(), put: put.into(), ..Default::default() };
        let mut e = [edit("dd", "𝔸"), edit("bb\n", "")];
        assert_eq!(apply("", old, &mut e, &[0, 1]), "∀a\ncc\n𝔸\n");
        assert_eq!((e[0].now, e[1].now), (3, 2));
        assert_eq!(apply("", old, &mut e, &[0]), "∀a\nbb\ncc\n𝔸\n");
        assert_eq!(apply("", old, &mut e, &[]), old);
        // 1 also changes a piece inside 0, and one in another file
        e[1].also = [("", "d"), ("other", "cc")].map(|(f, s)| Place { file: f.into(), start: at(s), end: at(s) + 1, put: "x".into() }).into();
        assert_eq!(apply("", old, &mut e, &[0, 1]), "∀a\ncc\n𝔸\n");
        assert_eq!(apply("", old, &mut e, &[1]), "∀a\ncc\nxd\n");
        assert_eq!(apply("other", old, &mut e, &[0, 1]), "∀a\nbb\nxc\ndd\n");
        // within a line: put in where another one takes something out, in the order of the edits
        e[0].also = ["x ", "w "].map(|put| Place { file: String::new(), start: at("cc"), end: at("cc"), put: put.into() }).into();
        e[1] = edit("cc\n", "");
        assert_eq!(apply("", old, &mut e, &[0, 1]), "∀a\nbb\nx w 𝔸\n");
        // a line above a piece that another one changes, and above one that goes
        e[0].also = vec![Place { file: String::new(), start: at("bb"), end: at("bb"), put: "open\n".into() }];
        e[1] = Edit { file: "other".into(), also: vec![Place { file: String::new(), start: at("bb"), end: at("bb") + 2, put: "B".into() }], ..Default::default() };
        assert_eq!(apply("", old, &mut e, &[0, 1]), "∀a\nopen\nB\ncc\n𝔸\n");
        e[1] = edit("bb\n", "");
        assert_eq!(apply("", old, &mut e, &[0, 1]), "∀a\ncc\n𝔸\n");
        // the first two of three words, each with a space of its own
        let mut e = [(0, 2), (1, 3)].map(|(start, end)| Edit { start, end, ..Default::default() });
        assert_eq!(apply("", "a b c", &mut e, &[0, 1]), " c");
        assert_eq!(disjoint(vec![edit("bb\ncc", ""), edit("cc\n", ""), edit("dd", "")]).1, 1);
    }
}

#[cfg(test)]
mod rows {
    use super::*;

    /// `apply` against `cells` of rows/Rows.lean, sign by sign, on random edits that lie apart, given in any order.
    #[test]
    fn apply_is_the_proved_one() {
        let mut x = 7u64;
        let mut dice = |n: usize| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x % n as u64) as usize };
        for _ in 0..100_000 {
            let old: String = (0..dice(30)).map(|_| ['a', 'b', '\n', ' '][dice(4)]).collect();
            let (mut edits, mut at) = (vec![], 0);
            loop {
                let start = at + dice(5);
                let end = start + dice(4);
                if end > old.len() { break }
                edits.push(Edit { file: "f".into(), start, end, put: ["", "X", "YZ", "L\n"][dice(4)].into(), ..Default::default() });
                at = end.max(start + 1);
            }
            (1..edits.len()).for_each(|i| edits.swap(i, dice(i + 1)));
            let on: Vec<usize> = (0..edits.len()).filter(|_| dice(3) > 0).collect();
            let mut want = String::new();
            for n in 0..=old.len() {
                on.iter().filter(|&&i| edits[i].start == n).for_each(|&i| want += &edits[i].put);
                if n < old.len() && !on.iter().any(|&i| edits[i].start <= n && n < edits[i].end) { want.push(old.as_bytes()[n] as char) }
            }
            assert_eq!(apply("f", &old, &mut edits, &on), want);
            assert!(edits.iter().all(|e| !e.lost));
        }
        let mut two = vec![Edit { file: "f".into(), start: 0, end: 4, put: "x".into(), ..Default::default() }, Edit { file: "f".into(), start: 2, end: 6, put: "y".into(), ..Default::default() }];
        apply("f", "abcdefgh", &mut two, &[0, 1]);
        assert!(!two[0].lost && two[1].lost);
    }
}
