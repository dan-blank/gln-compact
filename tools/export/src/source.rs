//! The commands of a Lean file from its text alone: declarations with their full names, and what stands between them.
use crate::text::blank;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Command {
    Theorem,
    Instance,
    Example,
    /// `def`, `structure`, ... under its keyword.
    Other(&'static str),
    /// `namespace`, `variable`, `open` ...: goes with the declarations of its file.
    Context,
    /// `notation`, `macro`, `elab`, `deriving instance` ...: may be needed without a trace in any term.
    Meta,
}

pub struct Item {
    pub command: Command,
    /// Full names as the export writes them, without «» and without the prefix of private names.
    pub names: Vec<String>,
    pub private: bool,
    /// The namespaces around it.
    pub space: String,
    /// The text inside `@[...]`.
    pub attributes: Vec<String>,
    /// The proof is `rfl`: `simp` and `dsimp` may use it without a trace.
    pub by_definition: bool,
    /// Bytes of the file: from the keyword's modifiers, and from the docstring, to the last character.
    pub start: usize,
    pub first_line: u32,
    pub last_line: u32,
    pub end: usize,
}

pub struct SourceFile {
    pub path: String,
    pub module: String,
    pub text: String,
    /// `text` with comments and strings blanked.
    pub code: String,
    pub imports: Vec<String>,
    pub items: Vec<Item>,
}

const MODIFIERS: [&str; 10] = ["private", "protected", "noncomputable", "public", "local", "scoped", "unsafe", "partial", "nonrec", "meta"];
/// Reserved words: they start a command wherever they stand.
const HARD: [&str; 19] = [
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "coinductive", "opaque", "axiom", "irreducible_def", "example", "namespace", "section", "end", "mutual",
    "variable", "universe",
];
/// These start a command only at the start of a line, or behind another command that is complete.
const CONTEXT: [&str; 14] = ["open", "export", "attribute", "set_option", "include", "omit", "seal", "unseal", "import", "module", "add_decl_doc", "suppress_compilation", "library_note", "prelude"];
const META: [&str; 26] = [
    "notation", "notation3", "infix", "infixl", "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax", "elab", "elab_rules", "deriving", "initialize", "builtin_initialize", "declare_syntax_cat",
    "simproc", "simproc_decl", "register_simp_attr", "register_option", "run_cmd", "run_meta", "initialize_simps_projections", "declare_aesop_rule_sets", "unif_hint", "dsimproc",
];

/// `p2m_open "A B"`, `p2m_export "X" "a b"`: the strings are blank in `code`, but belong to the command.
fn strings_end(text: &str, mut end: usize, to: usize) -> usize {
    while let Some(inner) = text[end..to].trim_start().strip_prefix('"') {
        let Some(n) = inner.find('"') else { break };
        end = to - inner.len() + n + 1;
    }
    end
}

pub fn in_word(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?')
}

fn word_at(code: &str, from: usize) -> &str {
    let rest = &code[from..];
    let mut quoted = false;
    let end = rest.find(|c| {
        quoted = c == '«' || quoted && c != '»';
        !(quoted || c == '»' || c == '.' || in_word(c))
    });
    rest[..end.unwrap_or(rest.len())].trim_end_matches('.')
}

fn skip_space(code: &str, from: usize) -> usize {
    code[from..].find(|c: char| !c.is_whitespace()).map_or(code.len(), |i| from + i)
}

/// The place behind the bracket that closes the one at `from`.
fn skip_group(code: &str, from: usize) -> usize {
    let mut depth = 0;
    for (i, c) in code.as_bytes()[from..].iter().enumerate() {
        match c {
            b'[' | b'(' | b'{' => depth += 1,
            b']' | b')' | b'}' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return from + i + 1;
        }
    }
    code.len()
}

fn keyword(list: &[&'static str], word: &str) -> Option<&'static str> {
    list.iter().find(|&&k| k == word).copied()
}

fn starts_command(word: &str) -> bool {
    word.starts_with("p2m_") || keyword(&MODIFIERS, word).or(keyword(&HARD, word)).or(keyword(&CONTEXT, word)).or(keyword(&META, word)).is_some()
}

/// `rfl`, also behind `by`, `exact`, `intro x` and `fun x =>`.
fn is_rfl(code: &str) -> bool {
    let Some((_, proof)) = code.rsplit_once(":=") else { return false };
    let words: Vec<&str> = proof.split(|c: char| c.is_whitespace() || c == ';').filter(|w| !w.is_empty()).collect();
    let Some((last, before)) = words.split_last() else { return false };
    let mut binders = false;
    matches!(*last, "rfl" | "Iff.rfl" | "HEq.rfl" | ".rfl" | "(rfl)")
        && before.iter().all(|w| {
            let start = matches!(*w, "intro" | "intros" | "fun");
            binders = start || binders && !matches!(*w, "by" | "exact" | "=>");
            binders || matches!(*w, "by" | "exact" | "=>")
        })
}

struct Reader<'a> {
    text: &'a str,
    code: &'a str,
    items: Vec<Item>,
    scopes: Vec<Option<String>>,
}

impl Reader<'_> {
    fn full(&self, name: &str) -> String {
        let name: String = name.chars().filter(|c| !matches!(c, '«' | '»')).collect();
        match name.strip_prefix("_root_.") {
            Some(root) => root.to_string(),
            None => self.scopes.iter().flatten().map(String::as_str).chain([name.as_str()]).collect::<Vec<_>>().join("."),
        }
    }

    fn space(&self) -> String {
        self.scopes.iter().flatten().map(String::as_str).collect::<Vec<_>>().join(".")
    }

    /// Ends the last command before `at`; if it is `... in`, returns its start: it belongs to the next one.
    fn close(&mut self, at: usize) -> Option<usize> {
        let last = self.items.last_mut()?;
        let text = self.code[..at].trim_end();
        last.end = text.len().max(last.start);
        if self.code[last.start..].starts_with("p2m_") {
            last.end = strings_end(self.text, last.end, at);
        }
        let prefix = matches!(last.command, Command::Context) && text.ends_with("in") && text[..text.len() - 2].ends_with(char::is_whitespace);
        if prefix { self.items.pop().map(|i| i.start) } else { None }
    }

    /// Where the docstring in front of `at` starts, if there is one.
    fn docstring(&self, at: usize) -> usize {
        let from = self.code[..at].trim_end().len();
        self.text[from..at].rfind("/--").map_or(at, |i| from + i)
    }

    fn read(&mut self) {
        let (code, mut at) = (self.code, 0);
        let mut modifiers: Option<usize> = None;
        let (mut private, mut attributes) = (false, vec![]);
        let (mut complete, mut before) = (true, "");
        while at < code.len() {
            let c = code[at..].chars().next().unwrap_or(' ');
            if c.is_whitespace() {
                at += c.len_utf8();
                continue;
            }
            if code[at..].starts_with("@[") {
                modifiers.get_or_insert(at);
                let end = skip_group(code, at + 1);
                attributes.push(code[at + 2..end].trim_end_matches(']').to_string());
                at = end;
                continue;
            }
            let word = word_at(code, at);
            if word.is_empty() {
                (modifiers, private, complete) = (None, false, false);
                attributes.clear();
                before = "";
                at += c.len_utf8();
                continue;
            }
            if keyword(&MODIFIERS, word).is_some() {
                modifiers.get_or_insert(at);
                // `scoped[NS] attribute ..`, `scoped[NS] notation ..`
                if word == "scoped" && code[at + word.len()..].starts_with('[') {
                    at = skip_group(code, at + word.len());
                    continue;
                }
                private |= word == "private";
                at += word.len();
                continue;
            }
            let start = modifiers.unwrap_or(at);
            let free = complete || start == 0 || code.as_bytes()[start - 1] == b'\n' || before == "in";
            let hard = keyword(&HARD, word).filter(|_| before != "deriving");
            let soft = free && (keyword(&CONTEXT, word).is_some() || word.starts_with("p2m_") || word.starts_with('#'));
            let meta = free && keyword(&META, word).is_some();
            let mut next = at + word.len();
            before = word;
            if hard.is_some() || soft || meta {
                complete = word.starts_with("p2m_");
                let start = self.close(start).unwrap_or_else(|| self.docstring(start));
                let (mut names, mut command) = (vec![], if meta { Command::Meta } else { Command::Context });
                let argument = |from: usize| {
                    let from = skip_space(code, from);
                    let word = word_at(code, from);
                    (word, from + word.len())
                };
                match word {
                    "namespace" => {
                        let (name, end) = argument(next);
                        self.scopes.extend(name.split('.').map(|p| Some(p.chars().filter(|c| !matches!(c, '«' | '»')).collect())));
                        (next, complete) = (end, true);
                    }
                    "section" | "end" => {
                        let line = code[next..].find('\n').map_or(code.len(), |i| next + i);
                        let (name, end) = argument(next);
                        let named = !name.is_empty() && end <= line && !starts_command(name);
                        let depth = if named { name.split('.').count() } else { 1 };
                        next = if named { end } else { next };
                        complete = true;
                        if word == "section" {
                            self.scopes.extend((0..depth).map(|_| None));
                        } else {
                            self.scopes.truncate(self.scopes.len().saturating_sub(depth));
                        }
                    }
                    "mutual" => {
                        self.scopes.push(None);
                        complete = true;
                    }
                    "variable" | "universe" => {}
                    "example" => command = Command::Example,
                    "attribute" => {
                        let from = skip_space(code, next);
                        next = if code[from..].starts_with('[') { skip_group(code, from) } else { next };
                    }
                    _ if hard.is_some() => {
                        command = match word {
                            "theorem" | "lemma" => Command::Theorem,
                            "instance" => Command::Instance,
                            _ => Command::Other(hard.unwrap_or("?")),
                        };
                        let (mut name, mut end) = argument(next);
                        if word == "class" && matches!(name, "inductive" | "abbrev") {
                            (name, end) = argument(end);
                        }
                        let from = skip_space(code, next);
                        if word == "instance" && code[from..].starts_with("(priority") {
                            (name, end) = argument(skip_group(code, from));
                        }
                        if !name.is_empty() {
                            names.push(self.full(name));
                            next = end;
                        }
                    }
                    _ => {}
                }
                self.items.push(Item { command, names, private, space: self.space(), attributes: std::mem::take(&mut attributes), by_definition: false, start, first_line: 0, last_line: 0, end: start });
            } else if word == "alias" && free {
                complete = false;
                let start = self.close(start).unwrap_or_else(|| self.docstring(start));
                let from = skip_space(code, next);
                let end = code[from..].find(":=").map_or(from, |i| from + i);
                let names = code[from..end].split(|c: char| c.is_whitespace() || matches!(c, '⟨' | '⟩' | ',')).filter(|n| !n.is_empty() && *n != "_").map(|n| self.full(n)).collect();
                next = end;
                self.items.push(Item { command: Command::Other("alias"), names, private, space: self.space(), attributes: std::mem::take(&mut attributes), by_definition: false, start, first_line: 0, last_line: 0, end: start });
            } else {
                complete = false;
                attributes.clear();
            }
            (modifiers, private) = (None, false);
            at = next;
        }
        self.close(code.len());
    }
}

pub fn read(path: &str, text: String) -> SourceFile {
    let code = blank(&text);
    let mut reader = Reader { text: &text, code: &code, items: vec![], scopes: vec![] };
    reader.read();
    let mut items = reader.items;
    let (mut line, mut at) = (1, 0);
    let mut line_of = |to: usize| {
        line += text.as_bytes()[at.min(to)..to].iter().filter(|&&c| c == b'\n').count() as u32;
        at = to.max(at);
        line
    };
    for item in &mut items {
        item.first_line = line_of(item.start);
        item.last_line = line_of(item.end);
        item.by_definition = item.command == Command::Theorem && is_rfl(&code[item.start..item.end]);
    }
    let imports = code
        .lines()
        .filter_map(|l| {
            let l = l.strip_prefix("public ").unwrap_or(l);
            let l = l.strip_prefix("meta ").unwrap_or(l).strip_prefix("import ")?.trim();
            Some(l.strip_prefix("all ").unwrap_or(l).to_string())
        })
        .collect();
    SourceFile { path: path.to_string(), module: path.trim_end_matches(".lean").replace('/', "."), imports, items, code, text }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scoped_attribute_is_its_own_command() {
        let f = read("A.lean", "local instance a : B := c\nscoped[N] attribute [instance] a\nlocal instance b : B := d\n".into());
        assert_eq!(f.items.iter().map(|i| (i.first_line, i.last_line, i.names.len())).collect::<Vec<_>>(), [(1, 1, 1), (2, 2, 0), (3, 3, 1)]);
    }

    #[test]
    fn names_and_lines() {
        let text = "import A\nnamespace X p2m_export \"X\" \"a b\" namespace Y.Z\n/-- doc -/\n@[simp, foo [a]] private theorem t.{u} (a : b) :\n    c := by\n  rfl\n\nopen Foo in\nlemma _root_.r : theorem' := by\n  open Bar in simp\nend Y.Z\nnoncomputable section\ninstance (priority := 100) i : A := b\ninstance : A := b\nderiving instance B for C\nend\nattribute [instance] q\nset_option m 4 in def «a b» := 1\nalias ⟨p, _⟩ := q\nend X\ntheorem e : f := fun x => rfl";
        let f = read("M/N.lean", text.into());
        let got: Vec<_> = f.items.iter().filter(|i| !matches!(i.command, Command::Context)).map(|i| (i.names.join(","), i.first_line, i.last_line, i.private, i.by_definition)).collect();
        let row = |n: &str, a, b, p, d| (n.to_string(), a, b, p, d);
        assert_eq!(got, [
            row("X.Y.Z.t", 3, 6, true, true),
            row("r", 8, 10, false, false),
            row("X.i", 13, 13, false, false),
            row("", 14, 14, false, false),
            row("", 15, 15, false, false),
            row("X.a b", 18, 18, false, false),
            row("X.p", 19, 19, false, false),
            row("e", 21, 21, false, true),
        ]);
        assert_eq!((f.module.as_str(), f.imports), ("M.N", vec!["A".to_string()]));
    }
}
