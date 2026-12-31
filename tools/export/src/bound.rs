//! Where in a piece of Lean text a word is a local name (`fun x`, `intro x`, `(x : T)`, `have x := ..`) or a field that gets a value, so that it
//! names no declaration there. In doubt a place is left out: then the word counts as a citation. `have x := x` cites the outer `x`, and a name
//! ends with its bracket, its bullet or its block.
use crate::source::in_word;
use std::collections::HashMap;

/// For each local name the stretches of bytes where it means the local one, and the word that binds it. Last: places that are never local (the name of a
/// case with arguments, `| foo x =>`, which Lean's index gives to a declaration).
#[derive(Default)]
pub struct Bound<'a>(HashMap<&'a str, Vec<(usize, usize, &'a str)>>, usize, std::collections::HashSet<usize>);

impl Bound<'_> {
    /// Whether the proof of a theorem starts before `at`.
    pub fn proof(&self, at: usize) -> bool {
        self.1 > 0 && at > self.1
    }

    /// The word (`fun`, `have`, ..) that makes the name a local one there.
    pub fn by(&self, name: &str, at: usize) -> Option<&str> {
        if self.2.contains(&at) {
            return None;
        }
        self.0.get(name)?.iter().find(|&&(from, to, _)| from <= at && at < to).map(|x| x.2)
    }

    pub fn has(&self, name: &str, at: usize) -> bool {
        self.by(name, at).is_some()
    }

    /// Whether the name is bound (or a field, or a constructor) at this very place, not only used there.
    #[allow(dead_code)]
    pub fn point(&self, name: &str, at: usize) -> bool {
        self.0.get(name).is_some_and(|v| v.iter().any(|&(from, to, _)| from == at && to == at + name.len()))
    }
}

struct Token {
    start: usize,
    end: usize,
    /// In characters.
    col: usize,
    first: bool,
}

const WORDS: [&str; 34] = [
    "by", "fun", "at", "with", "using", "from", "in", "rfl", "have", "haveI", "let", "letI", "set", "obtain", "show", "exact", "if", "then", "else", "match", "do", "where", "only", "generalizing", "Type",
    "Prop", "Sort", "rw", "simp", "intro", "calc", "forall", "exists", "_",
];

pub fn is_name(w: &str) -> bool {
    w.starts_with(|c: char| c.is_alphabetic() || c == '_') && !w.contains('.') && !WORDS.contains(&w)
}

struct Text<'a> {
    code: &'a str,
    tokens: Vec<Token>,
    /// How many brackets are open around a token, and the place of the one that closes the innermost.
    depth: Vec<u32>,
    close: Vec<usize>,
    open: Vec<Option<usize>>,
    /// First tokens of the lines.
    lines: Vec<usize>,
    /// The commas that belong to `∀ x,` and the like.
    comma: Vec<bool>,
    /// The `|` that start `| pattern =>`, with the place of the arrow.
    cases: HashMap<usize, usize>,
}

const QUANTIFIERS: [&str; 19] = ["∀", "∃", "∑", "∏", "⋃", "⋂", "⨆", "⨅", "∫", "∮", "⨁", "⨂", "⨍", "Σ", "Π", "∐", "⨿", "∯", "∰"];

impl<'a> Text<'a> {
    fn new(code: &'a str) -> Text<'a> {
        let mut t = Text { code, tokens: vec![], depth: vec![], close: vec![], open: vec![], lines: vec![], comma: vec![], cases: HashMap::new() };
        let (mut col, mut first, mut start) = (0, true, None::<Token>);
        for (at, c) in code.char_indices().chain([(code.len(), '\n')]) {
            if in_word(c) || matches!(c, '.' | '«' | '»') {
                start.get_or_insert(Token { start: at, end: at, col, first });
                first = false;
            } else {
                t.tokens.extend(start.take().map(|w| Token { end: at, ..w }));
                if !c.is_whitespace() {
                    let joined = t.tokens.last().is_some_and(|l| l.end == at && matches!((&code[l.start..l.end], c), (":", '=') | ("=", '>')));
                    if joined {
                        t.tokens.last_mut().expect("just looked at").end = at + c.len_utf8();
                    } else {
                        t.tokens.push(Token { start: at, end: at + c.len_utf8(), col, first });
                    }
                    first = false;
                }
            }
            (col, first) = if c == '\n' { (0, true) } else { (col + 1, first) };
        }
        let n = t.tokens.len();
        (t.close, t.comma) = (vec![n; n], vec![false; n]);
        let mut open: Vec<usize> = vec![];
        let mut around: Vec<Option<usize>> = Vec::with_capacity(n);
        let mut closed: HashMap<usize, usize> = HashMap::new();
        for i in 0..n {
            if matches!(t.word(i), ")" | "]" | "}" | "⟩" | "⦄" | "⟧") {
                open.pop().and_then(|o| closed.insert(o, i));
            }
            t.depth.push(open.len() as u32);
            around.push(open.last().copied());
            if matches!(t.word(i), "(" | "[" | "{" | "⟨" | "⦃" | "⟦") {
                open.push(i);
            }
            if t.tokens[i].first {
                t.lines.push(i);
            }
        }
        for i in 0..n {
            t.close[i] = around[i].and_then(|o| closed.get(&o)).copied().unwrap_or(n);
        }
        t.open = around;
        for i in 0..n {
            if QUANTIFIERS.contains(&t.word(i)) && let Some(c) = t.next(i, t.close[i].min(i + 400), |w| w == ",", |w| matches!(w, ":=" | "=>")) {
                t.comma[c] = true;
            }
            let pipe = i > 0 && t.word(i - 1) == "<" && t.tokens[i - 1].end == t.tokens[i].start;
            if t.word(i) == "|" && !pipe && let Some(a) = t.next(i, t.close[i].min(i + 80), |w| matches!(w, "=>" | "↦"), |w| matches!(w, ":=" | "fun" | "λ" | "by" | "|"))
                && !t.tokens[i + 1..=a].iter().any(|x| x.first) {
                t.cases.insert(i, a);
            }
        }
        t
    }

    fn word(&self, i: usize) -> &'a str {
        self.tokens.get(i).map_or("", |t| &self.code[t.start..t.end])
    }

    /// The next token on the same depth as `i` before `end` that `is`, unless one stands before it that `stops`.
    fn next(&self, i: usize, end: usize, is: impl Fn(&str) -> bool, stops: impl Fn(&str) -> bool) -> Option<usize> {
        let found = (i + 1..end.min(self.tokens.len())).filter(|&j| self.depth[j] == self.depth[i]).find(|&j| is(self.word(j)) || stops(self.word(j)))?;
        is(self.word(found)).then_some(found)
    }

    /// The first line behind `i` that starts left of `col`, but not behind the bracket around `i`.
    fn dedent(&self, i: usize, col: usize) -> usize {
        let from = self.lines.partition_point(|&l| l <= i);
        let end = self.close[i];
        self.lines[from..].iter().copied().take_while(|&l| l < end).find(|&l| self.tokens[l].col < col).unwrap_or(end)
    }

    /// The end of what stands behind `have x :=`, which starts in column `col`.
    fn value(&self, i: usize, col: usize) -> usize {
        let end = self.dedent(i, col + 1);
        self.next(i, end, |w| w == ";", |_| false).unwrap_or(end)
    }

    /// The step that `i` belongs to starts in this column.
    fn step(&self, i: usize) -> usize {
        let line = self.lines[self.lines.partition_point(|&l| l <= i) - 1];
        let starts = |j: usize| j == line || matches!(self.word(j - 1), "by" | ";" | "·" | "=>" | "↦" | "(" | "<;>");
        let j = (line..=i).rev().find(|&j| self.depth[j] <= self.depth[i] && starts(j) && self.word(j) != "·").unwrap_or(line);
        self.tokens[j].col
    }

    /// Whether a tactic starts here. `funext h`, `ext h`, `next h` can be terms, too, and then they bind nothing. In doubt no.
    fn tactic(&self, i: usize) -> bool {
        if i == 0 {
            return false;
        }
        let (prev, col) = (self.word(i - 1), self.tokens[i].col);
        if matches!(prev, "by" | ";" | "·" | "try" | "repeat" | "all_goals" | "any_goals" | "focus") || i > 1 && prev == ">" && self.word(i - 2) == ";" {
            return true;
        }
        let at = self.lines.partition_point(|&l| l <= i);
        // A step before it in the same column, also behind a bullet.
        let begins = |l: usize| self.tokens[if self.word(l) == "·" { l + 1 } else { l }].col;
        if self.tokens[i].first && self.lines[..at - 1].iter().rev().map(|&l| (l, begins(l))).find(|x| x.1 <= col).is_some_and(|x| x.1 == col && self.depth[x.0] == self.depth[i]) {
            return true;
        }
        // The body of a `fun` or of a case, or a bracket: a tactic if another step follows.
        let below = self.lines.get(at).is_some_and(|_| self.lines[at..].iter().find(|&&l| self.tokens[l].col <= col).is_some_and(|&l| l < self.close[i] && self.tokens[l].col == col));
        matches!(prev, "=>" | "↦" | "(" | "|" | "then" | "else") && (below || self.next(i, self.dedent(i, col), |w| w == ";", |_| false).is_some())
    }

    /// A universe level: behind `Type` or `Sort`, or in `.{..}`. No declaration can be meant there.
    fn level(&self, i: usize) -> bool {
        let sort = |i: usize| i > 0 && matches!(self.word(i - 1), "Type" | "Sort");
        let around = self.open[i];
        sort(i) || around.is_some_and(|o| self.word(o) == "(" && sort(o) && !self.tokens[o].first || self.word(o) == "{" && o > 0 && self.word(o - 1).ends_with('.') && self.tokens[o - 1].end == self.tokens[o].start)
    }

    /// `foo` in `{ foo := a, .. }`, `(foo := a)` and in the lines below `where`; not in `h : p foo := ..`.
    fn field(&self, i: usize, wher: Option<usize>) -> bool {
        let first = self.open[i].or(wher);
        let below = |f: usize| self.tokens[i].first && self.tokens.get(f + 1).is_some_and(|t| t.col == self.tokens[i].col);
        match first.map(|f| (f, self.word(f))) {
            Some((f, "(")) => f + 1 == i && self.word(i + 1) == ":=",
            Some((f, "{")) => f + 1 == i || below(f) || self.word(i - 1) == "with" || self.word(i - 1) == "," && !self.comma[i - 1],
            Some((f, "where")) => f + 1 == i || f < i && below(f),
            _ => false,
        }
    }

    /// Names in brackets that a pattern binds: all, but not the types behind `:`.
    fn pattern(&self, from: usize, to: usize) -> Vec<&'a str> {
        let (mut out, mut typed) = (vec![], None);
        let mut skip = from;
        for i in from..to {
            if i < skip {
                continue;
            }
            match self.word(i) {
                // `fun [Foo L]`: a class, no name; `[h : Foo L]` has one.
                "[" => skip = if self.word(i + 2) == ":" { i } else { self.close.get(i + 1).map_or(to, |c| c + 1) },
                ":" => typed = typed.or(Some(self.depth[i])),
                w if typed.is_some_and(|d| self.depth[i] < d) || typed == Some(self.depth[i]) && w == "," && !self.comma[i] => typed = None,
                w if typed.is_none() && is_name(w) => out.push(w),
                _ => {}
            }
        }
        out
    }

    /// Rule 10. The end of the body of `fun .. =>`, which Lean reads as far as it can: to the bracket around it, a comma, or the next step of the innermost
    /// block that is still open (`by`, `·`, `=>`, `where`, `calc`, `have`, ..). Without such a block: to the end of the declaration. A word that can stand
    /// behind a term (`at`, `with`, `:`, `:=`, `;`, `|`, ..) ends it, unless the body has a `by` of its own.
    fn body(&self, i: usize, arrow: usize) -> usize {
        let mut left = None;
        // The furthest left start of a line between the opener and `i`.
        let mut least = usize::MAX;
        for j in (0..i).rev().filter(|&j| self.depth[j] <= self.depth[i]) {
            let after = self.tokens[j + 1].col;
            if self.depth[j] < self.depth[i] {
                left = Some(after);
                break;
            }
            match self.word(j) {
                "by" | "·" | "=>" | "↦" | "where" | "calc" | "then" | "else" | "do" | "from" if least.min(if self.tokens[j + 1].first { after } else { usize::MAX }) >= after => { left = Some(after); break }
                "have" | "haveI" | "let" | "letI" | "show" | "set" | "obtain" | "replace" | "suffices" | "calc" if least > self.tokens[j].col => { left = Some(self.tokens[j].col); break }
                "first" | "|" | "match" | "if" => return arrow,
                _ => {}
            }
            if self.tokens[j].first {
                least = least.min(self.tokens[j].col);
            }
        }
        let own = matches!(self.word(arrow + 1), "by");
        let block = self.tokens.get(arrow + 2).map_or(0, |t| t.col);
        let mut binders = 0;
        for j in arrow + 1..self.close[i] {
            let (w, t) = (self.word(j), &self.tokens[j]);
            if t.first && left.is_some_and(|l| t.col <= l) || matches!(w, "termination_by" | "decreasing_by" | "deriving" | "where") {
                return j;
            }
            if self.depth[j] != self.depth[i] {
                continue;
            }
            // Its own `by` block ends where a line starts further left.
            if own && t.first && j > arrow + 2 && t.col < block {
                return j;
            }
            match w {
                "," if !self.comma[j] => return j,
                "∀" | "∃" | "∑" | "∏" | "∫" | "fun" | "λ" | "let" | "have" | "show" => binders += 1,
                "|" if t.first || self.cases.contains_key(&j) || self.word(j - 1) == "<" => return j,
                ":" | ":=" if !own && binders == 0 => return j,
                "at" | "with" | "using" | ";" | "then" | "else" | "from" if !own => return j,
                "|" if self.word(j - 1) == "<" && self.word(j + 1) == ">" => return j,
                _ => {}
            }
        }
        self.close[i]
    }

    /// Rule 10. `refine .. fun x => ?_ ..`: where the steps behind it start and where their block ends, if every hole of the `refine` stands in the body
    /// (`arrow` to `to`), so that every goal it leaves has the name. If one hole of several does: only the bullet of that hole. Named holes: nothing.
    fn leaves(&self, i: usize, arrow: usize, to: usize) -> Option<(usize, usize)> {
        let mut depth = self.depth[i];
        for k in (0..i).rev() {
            depth = depth.min(self.depth[k]);
            if self.depth[k] > depth {
                continue;
            }
            match self.word(k) {
                "by" | ";" | "·" | "|" | "<" => return None,
                "refine" if self.tactic(k) => {
                    let col = self.tokens[k].col;
                    let end = self.dedent(k, col + 1);
                    let end = self.next(k, end, |w| matches!(w, ";" | "<" | "|"), |_| false).unwrap_or(end);
                    if self.word(end) == "<" || self.word(end) == "|" {
                        return None;
                    }
                    let holes: Vec<usize> = (k..end).filter(|&j| self.word(j).starts_with('?')).collect();
                    let inside: Vec<usize> = (0..holes.len()).filter(|&h| arrow < holes[h] && holes[h] < to).collect();
                    if inside.is_empty() || holes.iter().any(|&j| self.word(j) != "?_") {
                        return None;
                    }
                    let block = self.dedent(k, col);
                    if inside.len() == holes.len() {
                        return Some((end, block));
                    }
                    // Some goals have the name: the bullets behind the `refine` say which steps are for which hole; the last goal may stand without one.
                    let [hole] = inside[..] else { return None };
                    let mut at = end;
                    for h in 0..holes.len() {
                        let bullet = at < block && self.tokens[at].first && self.word(at) == "·" && self.tokens[at].col == col;
                        if !bullet && h + 1 < holes.len() {
                            return None;
                        }
                        let next = if bullet { self.dedent(at, col + 1).min(block) } else { block };
                        if h == hole {
                            return Some((at, next));
                        }
                        at = next;
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    }

    /// `(x y : T)`, `{x : T}`: the names and the closing bracket.
    fn group(&self, i: usize) -> Option<(Vec<&'a str>, usize)> {
        if !matches!(self.word(i), "(" | "{" | "[" | "⦃") {
            return None;
        }
        let names: Vec<&str> = (i + 1..).map(|j| self.word(j)).take_while(|w| is_name(w) || *w == "_").collect();
        let close = *self.close.get(i + 1)?;
        (!names.is_empty() && self.word(i + 1 + names.len()) == ":").then_some((names, close))
    }
}

/// The names that a `variable` line binds.
pub fn arguments(code: &str) -> Vec<&str> {
    let t = Text::new(code);
    let groups = (0..t.tokens.len()).filter(|&i| t.depth[i] == 0).filter_map(|i| t.group(i)).flat_map(|g| g.0);
    groups.collect()
}

/// `code`: a declaration, whose own arguments hold to its end, or a `variable` line.
pub fn bound(code: &str) -> Bound<'_> {
    let t = Text::new(code);
    let n = t.tokens.len();
    let mut out = Bound::default();
    let place = |i: usize| t.tokens.get(i).map_or(code.len(), |t| t.start);
    // Of the declaration itself: its arguments, before the first `:` or `:=` outside brackets.
    let own = (0..n).find(|&i| t.depth[i] == 0 && matches!(t.word(i), "theorem" | "lemma" | "def" | "abbrev" | "instance" | "structure" | "class" | "inductive" | "example" | "opaque" | "axiom" | "irreducible_def"));
    if own.is_some_and(|k| matches!(t.word(k), "theorem" | "lemma")) {
        out.1 = (0..n).find(|&i| t.depth[i] == 0 && t.word(i) == ":=").map_or(0, |i| t.tokens[i].start);
    }
    let binder = std::cell::Cell::new("argument");
    let mut put = |names: Vec<&'_ str>, from: usize, to: usize| {
        for name in names {
            let at = name.as_ptr() as usize - code.as_ptr() as usize;
            // The binder itself, and where it holds.
            out.0.entry(&code[at..at + name.len()]).or_default().extend([(at, at + name.len(), binder.get()), (place(from), place(to), binder.get())]);
        }
    };
    let mut never = std::collections::HashSet::new();
    let fields = own.is_some_and(|k| matches!(t.word(k), "structure" | "class" | "inductive"));
    let head = own.map_or(n, |k| (k..n).find(|&i| t.depth[i] == 0 && matches!(t.word(i), ":" | ":=" | "where" | "|" | "extends")).unwrap_or(n));
    // Fields start in one column; what is further right is the rest of a type.
    let left = t.lines.iter().filter(|&&l| l > head).map(|&l| t.tokens[l].col).min().unwrap_or(0);
    let inductive = own.is_some_and(|k| t.word(k) == "inductive");
    for i in (0..head).filter(|&i| t.depth[i] == 0) {
        if let Some((names, close)) = t.group(i) {
            put(names, close, n);
        }
        if t.word(i) == "universe" {
            put((i + 1..n).map(|j| t.word(j)).take_while(|w| is_name(w)).collect(), i, i);
        }
    }
    binder.set("level");
    for i in (0..n).filter(|&i| is_name(t.word(i)) && t.level(i)) {
        put(vec![t.word(i)], i, i);
    }
    let wher = (0..n).find(|&i| t.depth[i] == 0 && t.word(i) == "where");
    for i in 0..n {
        let (w, col) = (t.word(i), t.tokens[i].col);
        binder.set(w);
        let line = |i: usize| t.lines.get(t.lines.partition_point(|&l| l <= i)).copied().unwrap_or(n).min(t.close[i]);
        // Names up to the end of the line, brackets to their end.
        let names_from = |from: usize| -> (Vec<&str>, usize) {
            let mut j = from;
            while j < n && (t.depth[j] > t.depth[i] || is_name(t.word(j)) || matches!(t.word(j), "_" | "rfl" | "-" | "|" | "@" | "⟨" | "(" | ")" | "⟩")) && (t.depth[j] > t.depth[i] || matches!(t.word(j), ")" | "⟩") || j < line(i)) && j < t.close[i] {
                j += 1;
            }
            (t.pattern(from, j), j)
        };
        match w {
            _ if t.word(i + 1) == ":=" && is_name(w) && t.field(i, wher) => put(vec![w], i, i + 1),
            "fun" | "λ" => {
                let end = t.close[i].min(i + 200);
                let Some(arrow) = t.next(i, end, |w| matches!(w, "=>" | "↦"), |w| matches!(w, ":=" | "fun" | "λ")) else { continue };
                let first = t.lines[t.lines.partition_point(|&l| l <= i) - 1];
                // `refine fun x => ?_` leaves `x` to the steps that follow.
                let leaves = matches!(t.word(first), "refine" | "refine'" | "apply" | "use" | "convert" | "suffices");
                let to = t.dedent(arrow, t.tokens[first].col + usize::from(!leaves));
                let to = (arrow + 1..to).find(|&j| t.depth[j] == t.depth[i] && t.word(j) == "," && !t.comma[j]).unwrap_or(to);
                // `a <|> b`, `first | a | b`: another try does not have the name.
                let first = t.lines[t.lines.partition_point(|&l| l <= i) - 1];
                let tries = (first..i).any(|j| t.word(j) == "first");
                let to = (arrow + 1..to).find(|&j| t.depth[j] == t.depth[i] && t.word(j) == "|" && (tries || t.word(j - 1) == "<" && t.word(j + 1) == ">")).unwrap_or(to);
                put(t.pattern(i + 1, arrow), arrow, to);
                let far = if tries { arrow } else { t.body(i, arrow) };
                if far > to {
                    put(t.pattern(i + 1, arrow), arrow, far);
                }
                if let Some((from, end)) = t.leaves(i, arrow, far.max(to)) {
                    put(t.pattern(i + 1, arrow), from, end);
                }
            }
            // `⋃₀ s` binds nothing.
            _ if QUANTIFIERS.contains(&w) && t.word(i + 1).starts_with('₀') && t.tokens[i + 1].start == t.tokens[i].end => {}
            _ if QUANTIFIERS.contains(&w) => {
                let Some(comma) = t.next(i, t.close[i].min(i + 400), |w| w == ",", |w| matches!(w, ":=" | "=>")) else { continue };
                let first = t.lines[t.lines.partition_point(|&l| l <= i) - 1];
                let to = t.dedent(comma, t.tokens[first].col);
                let to = (comma + 1..to).find(|&j| t.depth[j] == t.depth[i] && (t.word(j) == ":=" || t.word(j) == "," && !t.comma[j])).unwrap_or(to);
                let mut j = i + 1;
                while j < comma && !is_name(t.word(j)) && !matches!(t.word(j), "_" | ":" | "(" | "[" | "{" | "⦃" | "⟨") {
                    j += 1;
                }
                while j < comma {
                    if let Some((names, close)) = t.group(j) {
                        put(names, close, to);
                        j = close + 1;
                    } else if is_name(t.word(j)) || t.word(j) == "_" {
                        put(t.pattern(j, j + 1), comma, to);
                        j += 1;
                    } else if matches!(t.word(j), "(" | "[" | "{" | "⦃" | "⟨") {
                        // `∀ [Ring R]` has no name, `∀ {x}` and `∃ ⟨x, y⟩` have.
                        let close = t.close.get(j + 1).copied().unwrap_or(n).min(comma);
                        if t.word(j) == "⟨" || (j + 1..close).all(|k| is_name(t.word(k))) && t.word(j) != "[" {
                            put(t.pattern(j + 1, close), comma, to);
                        }
                        j = close + 1;
                    } else {
                        break;
                    }
                }
            }
            "{" => {
                let close = t.close.get(i + 1).copied().unwrap_or(n);
                if is_name(t.word(i + 1)) && matches!(t.word(i + 2), ":" | "∈" | "|" | "/") {
                    let bar = t.next(i + 1, close, |w| matches!(w, "|" | "/"), |_| false);
                    put(vec![t.word(i + 1)], bar.unwrap_or(close), close);
                }
            }
            "|" if t.cases.contains_key(&i) => {
                let arrow = t.cases[&i];
                let to = t.dedent(arrow, col + 1);
                let next = |&j: &usize| t.depth[j] == t.depth[i] && t.cases.contains_key(&j) && (!t.tokens[j].first || t.tokens[j].col <= col);
                let to = (arrow..to).find(next).unwrap_or(to);
                // The first word can be a constructor: `| foo x => ..`.
                // `| @foo a x =>` names the case, too.
                let i = i + usize::from(t.word(i + 1) == "@");
                if arrow == i + 2 {
                    put(t.pattern(i + 1, i + 2), i, i);
                } else if is_name(t.word(i + 1)) && t.word(i + 2) != "," {
                    never.insert(t.tokens[i + 1].start);
                }
                put(t.pattern(i + 2, arrow), arrow, to);
            }
            "ext" | "ext1" | "funext" | "by_contra" | "by_contra!" | "next" | "choose" | "case" if !t.tactic(i) => {}
            // `funext (foo x)` is a term, `funext (x : T)` binds.
            "ext" | "ext1" | "funext" | "by_contra" | "by_contra!" if t.word(i + 1) == "(" && t.group(i + 1).is_none() => {}
            // `grind [intro Foo]`; and a step that may not run at all, or only for some goals.
            "intro" | "intros" | "rintro" | "rename_i" | "choose!" if t.open[i].is_some_and(|o|  t.word(o) == "[") || i > 0 && matches!(t.word(i - 1), "refine" | "exact" | "apply" | "try" | "repeat" | "any_goals" | "first" | "|") => {}
            "intro" | "intros" | "rintro" | "ext" | "ext1" | "funext" | "by_contra" | "by_contra!" | "rename_i" | "next" | "choose" | "choose!" | "case" => {
                let (mut names, mut end) = names_from(i + 1 + usize::from(w == "case"));
                // Behind `intro` stand only patterns, up to the end of the line: `intro x exact` calls one `exact`.
                if w == "intro" && t.word(end) == "exact" && end < line(i) {
                    end = (end..line(i)).find(|&j| !t.word(j).starts_with(|c: char| c.is_alphabetic() || c == '_') || t.word(j).contains('.')).unwrap_or(line(i));
                    names.extend((i + 1..end).map(|j| t.word(j)).filter(|w| is_name(w)));
                }
                // `next x => ..`, `case a x => ..`: only what stands behind the arrow.
                let to = if matches!(t.word(end), "=>" | "↦") { t.dedent((end + 1).min(n - 1), col + 1) } else { t.dedent(i, t.step(i)) };
                put(names, end, to);
            }
            "with" if t.word(t.next(i, n, |_| true, |_| false).unwrap_or(n)) != "|" => {
                if (0..i).rev().find(|&j| t.depth[j] < t.depth[i]).is_some_and(|j| t.word(j) == "{") {
                    continue;
                }
                // `∑ x with p x, f x`
                if (i.saturating_sub(100)..i).any(|q| t.depth[q] == t.depth[i] && QUANTIFIERS.contains(&t.word(q)) && t.next(q, n, |w| w == ",", |w| matches!(w, ":=" | "=>")).is_some_and(|c| c > i)) {
                    continue;
                }
                let (names, end) = names_from(i + 1);
                put(names, end, t.dedent(i, t.step(i)));
            }
            "have" | "haveI" | "let" | "letI" | "set" | "obtain" | "replace" | "suffices" | "by_cases" => {
                let end = t.value(i, col);
                let sign = t.next(i, end, |w| matches!(w, ":" | ":=" | "from" | "|"), |_| false).unwrap_or(end);
                if !matches!(t.word(sign), ":" | ":=") {
                    continue;
                }
                let pattern = w == "obtain" || t.word(i + 1) == "⟨";
                // `suffices p a by ..` names nothing.
                if matches!(w, "suffices" | "by_cases") && !pattern && sign != i + 2 {
                    continue;
                }
                let names = if pattern { t.pattern(i + 1, sign) } else { t.pattern(i + 1, i + 2) };
                if !pattern {
                    for j in i + 2..sign {
                        if let Some((names, close)) = t.group(j).filter(|_| t.depth[j] == t.depth[i]) {
                            put(names, close, end);
                        }
                    }
                }
                if w == "suffices" {
                    let by = t.next(i, end, |w| matches!(w, "by" | "from"), |_| false).unwrap_or(end);
                    put(names, by, end);
                } else {
                    put(names, end, t.dedent(i, col).max(end));
                }
            }
            _ if fields && i > head && t.depth[i] == 0 && is_name(w) && (t.tokens[i].first && col == left || inductive && t.word(i - 1) == "|") => {
                // A field or a constructor, and its arguments.
                let end = t.dedent(i, col + 1);
                let sign = t.next(i, end, |w| w == ":", |w| w == ":=").unwrap_or(end);
                if t.word(i - 1) == "|" || t.word(sign) == ":" {
                    put(vec![w], i, i + 1);
                    if t.word(i - 1) != "|" {
                        put(vec![w], end, n);
                    }
                    for j in i + 1..sign {
                        if let Some((names, close)) = t.group(j).filter(|_| t.depth[j] == 0) {
                            put(names, close, end);
                        }
                    }
                }
            }
            _ if is_name(w) && i > head && t.field(i, wher) && is_name(t.word(i + 1)) => {
                // `field x y := ..`
                let end = t.value(i, col);
                let sign = (i + 1..end).find(|&j| !(is_name(t.word(j)) || t.word(j) == "_")).unwrap_or(end);
                if t.word(sign) == ":=" {
                    put(vec![w], i, i + 1);
                    put(t.pattern(i + 1, sign), sign, end);
                }
            }
            _ => {}
        }
    }
    out.2 = never;
    // `clear foo` and other steps that take a local name away: until the end of their block the word means the declaration again, or a new binder's name.
    for i in (0..n).filter(|&i| matches!(t.word(i), "clear" | "revert" | "subst" | "cases" | "cases'" | "rcases" | "induction" | "induction'") && t.tactic(i)) {
        let end = (i + 1..n).find(|&j| t.tokens[j].first || !is_name(t.word(j))).unwrap_or(n);
        let last = if matches!(t.word(i), "clear" | "revert" | "subst") { end } else { end.min(i + 2) };
        let (from, to) = (place(end), place(t.dedent(i, t.step(i))));
        for w in (i + 1..last).map(|j| t.word(j)) {
            let Some(v) = out.0.get_mut(w) else { continue };
            // A binder behind the step starts later and stays.
            let old = std::mem::take(v);
            v.extend(old.into_iter().flat_map(|(a, b, k)| if a < from && from < b { vec![(a, from, k), (to.max(from), b, k)] } else { vec![(a, b, k)] }).filter(|x| x.0 < x.1));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every `foo` in the text: `l` where it is local, `C` where it cites. `Foo` is never looked at.
    fn see(text: &str) -> String {
        let code = crate::text::blank(text);
        let b = bound(&code);
        code.match_indices("foo").filter(|(i, _)| !code[..*i].ends_with(|c| in_word(c)) && !code[i + 3..].starts_with(in_word)).map(|(i, _)| if b.has("foo", i) { 'l' } else { 'C' }).collect()
    }

    #[test]
    fn the_word_means_the_declaration() {
        for (text, want) in [
            ("theorem t : p := by\n  have foo := foo x\n  exact foo", "lCl"),
            ("theorem t : p := by\n  have foo : q := by\n    exact foo\n  exact foo", "lCl"),
            ("theorem t : p := by\n  obtain ⟨foo, h⟩ := foo x\n  exact foo", "lCl"),
            ("theorem t : p := by\n  constructor\n  · intro foo\n    exact foo\n  · exact foo", "llC"),
            ("theorem t : p := by\n  exact ⟨fun foo => foo, foo⟩", "llC"),
            ("theorem t : p := by\n  have h : ∀ foo, q foo := foo\n  exact foo", "llCC"),
            ("theorem t : ∀ foo, q foo := by\n  exact foo", "llC"),
            ("theorem t : p := by\n  exact (foo : ℝ)", "C"),
            ("theorem t : p := by\n  simp [foo]", "C"),
            ("theorem t : p := by\n  cases h with\n  | inl foo => exact foo\n  | inr h => exact foo", "llC"),
            ("theorem t (h : foo) : p := foo", "CC"),
            ("theorem t : p := by\n  have h := fun foo => foo\n  exact foo", "llC"),
            ("theorem t : p := by\n  let s := {foo | q foo}\n  exact foo", "llC"),
            ("theorem t : p := by\n  let s := {foo, a}\n  exact h", "C"),
            ("def d : S := { foo := foo }", "lC"),
            ("theorem t : p := by\n  exact h (foo := foo)", "lC"),
            ("theorem t : p := by\n  suffices foo : q by exact h foo\n  exact foo", "llC"),
            ("theorem t : q foo := by\n  exact h", "C"),
            ("theorem t :\n    foo := by\n  have h : q a\n      foo := by simp\n  exact h", "CC"),
            ("def d : S where\n  a := 1\n  foo := h fun x =>\n    foo", "lC"),
            ("def d : S := { a := 1, foo := foo }", "lC"),
            ("macro \"m\" : tactic => `(tactic| exact foo)", "C"),
            ("open Bar in\ntheorem t : p := foo", "C"),
            ("theorem t : p := by\n  intro x; exact foo -- foo\n  /- foo -/ exact foo", "CC"),
            ("theorem t (x : T) :\n    (foo x : T) = foo := by\n  simp only [foo, x]", "CCC"),
            // `funext` and `ext` are also terms: there they bind nothing.
            ("theorem t : p := by\n  have h : a = 0 := by_contra (foo h)\n  exact foo", "CC"),
            ("theorem t : p := by\n  have h : f = g := funext (foo h)\n  exact foo", "CC"),
            ("theorem t : p := by\n  have h : f = g :=\n    funext (foo h)\n  exact foo", "CC"),
            ("theorem t : p := funext foo", "C"),
            ("theorem t : p := by\n  exact h (funext foo) foo", "CC"),
            ("theorem t : p := by\n  rw [funext foo, foo]", "CC"),
            ("theorem t : p :=\n  h fun x => ext (foo x)", "C"),
            ("theorem t : p := by\n  exact h fun x =>\n    funext foo", "C"),
            ("theorem t : p := by\n  exact ih (N := next N (foo f)) foo", "CC"),
            ("theorem t : ∃ _ : foo p, q (foo x) := h", "CC"),
            ("theorem t : ∀ [foo] {x : T}, foo x := h", "CC"),
            ("theorem t : p := by\n  have : ∑ x with foo x, 1 = foo y := h\n  exact foo", "CCC"),
            ("theorem t : p := by\n  have h := fun (g : ∀ a, foo a) (k : {c : S | foo c}) => foo g\n  exact foo", "CCCC"),
            ("theorem t : p := by\n  obtain ⟨n, (h : ∀ x, foo x = n)⟩ := g\n  exact foo", "CC"),
            ("theorem t : p := by\n  suffices foo a ≤ b by\n    have : q := foo\n    exact h\n  exact foo", "CCC"),
            ("theorem t : p := by\n  induction n with\n  | foo => rw [a, foo]\n  | succ n => exact h", "lC"),
            ("theorem t : p := by\n  rcases h with h | h\n  · rw [foo]\n  · exact g fun x => foo", "CC"),
            ("theorem t : p := h <| foo.trans <| by\n  cases a with | inl x => exact foo", "CC"),
            ("structure S where\n  foo : ∀ t, foo t = a", "lC"),
            ("structure S where\n  a : q →\n    foo x → ∃ y : T, foo y", "CC"),
            ("structure S where\n  a : |foo x| ≤ 1\n  b : foo = foo", "CCC"),
            ("structure S extends T (foo a : B) where\n  a : foo", "CC"),
            ("theorem t.{foo} (α : Type foo) : foo = a := h", "llC"),
        ] {
            assert_eq!(see(text), want, "{text}");
        }
    }

    #[test]
    fn the_word_is_local() {
        for (text, want) in [
            ("theorem t {foo : T} (h : q foo) : p foo := by\n  exact foo", "llll"),
            ("variable {foo : T} (h : q foo)", "ll"),
            ("theorem t.{foo} (α : Type foo) : p := h", "ll"),
            ("theorem t : p := by\n  refine fun foo => ?_\n  exact foo", "ll"),
            ("theorem t : p := by\n  rcases h with ⟨foo, h⟩ | h\n  · exact foo\n  · exact h", "ll"),
            ("theorem t : p := by\n  rintro x ⟨foo, h⟩\n  simp [foo]", "ll"),
            ("theorem t : p := by\n  set foo := f x with h\n  rw [foo]", "ll"),
            ("theorem t : p := by\n  exact ∑ foo ∈ s, ∫ y, g foo y", "ll"),
            ("theorem t : p := by\n  intro x foo; exact foo", "ll"),
            ("theorem t : p := fun x foo ↦ ∃ y, q foo y", "ll"),
            ("structure S where\n  foo : T\n  bar : q foo", "ll"),
            ("inductive S where\n  | foo : T → S\n  | bar (foo : T) : q foo", "lll"),
            ("instance : S where\n  mul foo b := foo * b", "ll"),
            ("theorem t : p := by\n  filter_upwards [h] with x foo\n  exact foo", "ll"),
            ("theorem t : p := by\n  funext foo\n  exact foo", "ll"),
            ("theorem t : ∀ {foo}, q foo := h", "ll"),
            ("theorem t : ∀ _ foo, q foo := h", "ll"),
            ("theorem t (α : Type (max v foo)) : a.{foo, v} := h", "ll"),
            ("theorem t : p := by\n  simp\n  funext foo\n  exact foo", "ll"),
            ("theorem t : p := by\n  funext x; ext foo; exact foo", "ll"),
            ("theorem t : p := by\n  constructor\n  · ext foo\n    exact foo", "ll"),
            ("theorem t : p := by\n  cases h with\n  | inl h =>\n    ext foo\n    exact foo", "ll"),
            ("theorem t : p := by\n  congr 1 <;> (ext foo; exact foo)", "ll"),
        ] {
            assert_eq!(see(text), want, "{text}");
        }
    }

    /// Rule 10: how far a name reaches. `l` local (frees the declaration), `C` the word holds it.
    #[test]
    fn how_far_a_name_reaches() {
        let mut bad = vec![];
        for (text, want) in [
            // `fun` to the end of the declaration, although the lines behind stand further left than its own.
            ("theorem t :\n    p → q := fun ⟨a, foo, c⟩ => by\n  simp\n  exact h foo", "ll"),
            ("theorem t : p := by\n  exact g (fun foo => by\n    simp; exact foo) foo", "llC"),
            ("theorem t : p := by\n  have h : q := g\n    fun foo => by\n    exact foo\n  exact foo", "llC"),
            ("theorem t : p := by\n  have h := g\n      fun foo =>\n    k foo\n  exact foo", "llC"),
            ("theorem t : p := by\n  exact ⟨g, fun foo =>\n    k foo, foo⟩", "llC"),
            ("def d : S where\n  a := g\n      fun foo =>\n    k foo\n  b := foo", "llC"),
            ("theorem t : p := by\n  first | exact fun foo => k | exact foo", "lC"),
            ("theorem t : p := by\n  exact fun foo => k <|> exact foo", "lC"),
            ("theorem t : p := by\n  · exact g\n      fun foo =>\n    k foo\n  · exact foo", "lCC"),
            ("def d : p := fun foo =>\n  k foo\ntermination_by foo", "llC"),
            ("theorem t : p := by\n  exact h fun {L : Type} [foo L] => g", "C"),
            // `refine` with holes.
            ("theorem t : p := by\n  refine ⟨a, fun foo => ?_⟩\n  exact foo", "ll"),
            ("theorem t : p := by\n  refine ⟨fun foo => ?_, fun h => ?_⟩\n  · exact foo\n  · exact foo", "llC"),
            ("theorem t : p := by\n  refine ⟨fun h => ?_, fun foo => ?_⟩\n  · exact foo\n  exact foo", "lCl"),
            ("theorem t : p := by\n  refine ⟨fun foo => ?_, fun h => ?_⟩\n  exact foo", "lC"),
            ("theorem t : p := by\n  refine ⟨fun foo => ?a, ?b⟩\n  · exact foo", "lC"),
            ("theorem t : p := by\n  refine ⟨fun foo => k, ?_⟩\n  exact foo", "lC"),
            ("theorem t : p := by\n  constructor\n  · refine ⟨fun foo => ?_⟩\n    exact foo\n  · exact foo", "llC"),
            // Taken away again, in this block only.
            ("theorem t : p := by\n  intro foo\n  clear foo\n  exact foo", "llC"),
            ("theorem t : p := by\n  intro foo\n  revert foo\n  intro foo\n  exact foo", "llll"),
            ("theorem t : p := by\n  intro foo\n  constructor\n  · subst foo\n    exact foo\n  · exact foo", "llCl"),
            ("theorem t : p := by\n  intro foo\n  cases foo with\n  | inl h => exact foo", "llC"),
            // Steps that may not run, and words that are no steps.
            ("theorem t : p := by\n  try intro foo\n  exact foo", "CC"),
            ("theorem t : p := by\n  grind [cases foo, intro foo]", "CC"),
            ("theorem t : p := by\n  intro x exact foo\n  exact foo", "ll"),
            ("theorem t : p := by\n  intro x; exact foo", "C"),
            ("theorem t : p := by\n  simp\n  funext (foo x)", "C"),
            ("theorem t : p := by\n  simp\n  funext (foo : T)\n  exact foo", "ll"),
            // The name of a case with arguments; `⋃₀`; bars in a type.
            ("theorem t : p := by\n  induction n with\n  | foo h a => exact h", "C"),
            ("theorem t : p := by\n  induction n with\n  | @foo h a => exact foo h", "CC"),
            ("theorem t : p := by\n  have : x ∈ ⋃₀ foo a, q := h", "C"),
            ("theorem t : p := by\n  obtain ⟨q, (h : ∑ v, |foo v| < 1)⟩ := g\n  exact foo", "CC"),
            // Not on the list of forms: these hold.
            ("theorem t : p := by\n  my_intro foo\n  exact foo", "CC"),
            ("theorem t : p := by\n  obtain ⟨foo⟩ | h := g\n  · exact foo\n  · exact foo", "CCC"),
            ("theorem t : p := by\n  rename q => foo\n  exact foo", "CC"),
            // The other forms, both sides.
            ("theorem t : p := by\n  · next foo =>\n    exact foo\n  · exact foo", "llC"),
            ("theorem t : p := by\n  constructor\n  · rename_i foo\n    exact foo\n  · exact foo", "llC"),
            ("theorem t : p := by\n  constructor\n  case a foo => exact foo\n  exact foo", "llC"),
            ("theorem t : p := by\n  match h with\n  | ⟨foo, b⟩ => exact foo\n  exact foo", "llC"),
        ] {
            if see(text) != want { bad.push(format!("{} {want} {text:?}", see(text))); }
        }
        assert!(bad.is_empty(), "{bad:#?}");
    }
}
