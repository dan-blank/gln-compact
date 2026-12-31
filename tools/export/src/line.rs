//! One line of the format of `lean4export` 3.1.0 as a value. The frequent kinds are read by hand, the rare ones by serde_json.
use serde_json::Value;

pub type NameId = u32;
pub type LevelId = u32;
pub type ExprId = u32;

/// A step of a hierarchical name.
pub enum Part {
    Text(Box<str>),
    Number(u64),
}

pub enum Level {
    Succ(LevelId),
    Max(LevelId, LevelId),
    Imax(LevelId, LevelId),
    Param(NameId),
}

/// A term. Binder names and binder kinds are left out: the exporter makes terms that differ only there one, with the names of the first.
pub enum Expr {
    App { fun: ExprId, arg: ExprId },
    Lam { ty: ExprId, body: ExprId },
    Pi { ty: ExprId, body: ExprId },
    Let { ty: ExprId, value: ExprId, body: ExprId },
    Var(u32),
    Sort(LevelId),
    Const { name: NameId, levels: Vec<LevelId> },
    Proj { structure: NameId, index: u32, of: ExprId },
    Nat(Box<str>),
    Str(Box<str>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum Kind {
    Theorem,
    Def,
    Opaque,
    Axiom,
    Quot,
    Inductive,
    Ctor,
    Rec,
}

impl Kind {
    pub const ALL: [Kind; 8] = [Kind::Theorem, Kind::Def, Kind::Opaque, Kind::Axiom, Kind::Quot, Kind::Inductive, Kind::Ctor, Kind::Rec];

    pub fn text(self) -> &'static str {
        match self {
            Kind::Theorem => "theorem",
            Kind::Def => "def",
            Kind::Opaque => "opaque",
            Kind::Axiom => "axiom",
            Kind::Quot => "quot",
            Kind::Inductive => "inductive",
            Kind::Ctor => "ctor",
            Kind::Rec => "rec",
        }
    }

    pub fn parse(text: &str) -> Option<Kind> {
        Kind::ALL.into_iter().find(|k| k.text() == text)
    }
}

/// A constant: the value of a definition or theorem, the right sides of the rules of a recursor, or nothing.
pub struct Decl {
    pub kind: Kind,
    pub name: NameId,
    pub levels: Vec<NameId>,
    pub ty: ExprId,
    pub values: Vec<ExprId>,
}

pub enum Line {
    Meta(String),
    Name { id: NameId, prefix: NameId, part: Part },
    Level { id: LevelId, level: Level },
    Expr { id: ExprId, expr: Expr },
    /// One constant, or an inductive type with everything that comes with it.
    Decls(Vec<Decl>),
}

struct Cursor<'a>(&'a [u8]);

impl Cursor<'_> {
    fn eat(&mut self, text: &[u8]) -> Option<()> {
        self.0 = self.0.strip_prefix(text)?;
        Some(())
    }

    fn num(&mut self) -> Option<u32> {
        let len = self.0.iter().take_while(|c| c.is_ascii_digit()).count();
        if len == 0 {
            return None;
        }
        let (digits, rest) = self.0.split_at(len);
        self.0 = rest;
        digits.iter().try_fold(0u32, |n, c| n.checked_mul(10)?.checked_add(u32::from(c - b'0')))
    }

    fn after(&mut self, text: &[u8]) -> Option<u32> {
        self.eat(text)?;
        self.num()
    }

    fn end(&self, text: &[u8]) -> Option<()> {
        (self.0 == text).then_some(())
    }

    /// `{"binderInfo":"..","body":N,"name":N,"type":N}`
    fn binder(&mut self) -> Option<(ExprId, ExprId)> {
        self.eat(b"{\"binderInfo\":\"")?;
        self.0 = &self.0[self.0.iter().position(|&c| c == b'"')?..];
        let body = self.after(b"\",\"body\":")?;
        self.after(b",\"name\":")?;
        let ty = self.after(b",\"type\":")?;
        self.eat(b"}")?;
        Some((ty, body))
    }

    /// A string without escapes.
    fn plain(&mut self) -> Option<Box<str>> {
        self.eat(b"\"")?;
        let len = self.0.iter().position(|&c| c == b'"' || c == b'\\')?;
        let text = std::str::from_utf8(&self.0[..len]).ok()?.into();
        self.0 = &self.0[len..];
        self.eat(b"\"")?;
        Some(text)
    }
}

/// The frequent kinds in the exact spelling of the exporter (keys sorted, no spaces); `None`: not one of them.
fn frequent(line: &[u8]) -> Option<Line> {
    let mut c = Cursor(line);
    match line.get(2)? {
        b'a' => {
            let arg = c.after(b"{\"app\":{\"arg\":")?;
            let fun = c.after(b",\"fn\":")?;
            let id = c.after(b"},\"ie\":")?;
            c.end(b"}")?;
            Some(Line::Expr { id, expr: Expr::App { fun, arg } })
        }
        b'f' => {
            c.eat(b"{\"forallE\":")?;
            let (ty, body) = c.binder()?;
            let id = c.after(b",\"ie\":")?;
            c.end(b"}")?;
            Some(Line::Expr { id, expr: Expr::Pi { ty, body } })
        }
        b'c' => {
            let name = c.after(b"{\"const\":{\"name\":")?;
            c.eat(b",\"us\":[")?;
            let mut levels = vec![];
            while c.eat(b"]").is_none() {
                levels.push(c.num()?);
                let _ = c.eat(b",");
            }
            let id = c.after(b"},\"ie\":")?;
            c.end(b"}")?;
            Some(Line::Expr { id, expr: Expr::Const { name, levels } })
        }
        b'i' if line.get(3) == Some(&b'e') => {
            let id = c.after(b"{\"ie\":")?;
            c.eat(b",\"lam\":")?;
            let (ty, body) = c.binder()?;
            c.end(b"}")?;
            Some(Line::Expr { id, expr: Expr::Lam { ty, body } })
        }
        b'i' if line.get(3) == Some(&b'n') => {
            let id = c.after(b"{\"in\":")?;
            if c.eat(b",\"str\":{\"pre\":").is_some() {
                let prefix = c.num()?;
                c.eat(b",\"str\":")?;
                let part = Part::Text(c.plain()?);
                c.end(b"}}")?;
                Some(Line::Name { id, prefix, part })
            } else {
                let number = c.after(b",\"num\":{\"i\":")?;
                let prefix = c.after(b",\"pre\":")?;
                c.end(b"}}")?;
                Some(Line::Name { id, prefix, part: Part::Number(number.into()) })
            }
        }
        _ => None,
    }
}

fn field<'a>(v: &'a Value, key: &str) -> Result<&'a Value, String> {
    v.get(key).ok_or_else(|| format!("no field `{key}`"))
}

fn small(v: &Value) -> Result<u32, String> {
    v.as_u64().and_then(|n| u32::try_from(n).ok()).ok_or_else(|| format!("not a number below 2^32: {v}"))
}

fn num(v: &Value, key: &str) -> Result<u32, String> {
    small(field(v, key)?).map_err(|e| format!("`{key}`: {e}"))
}

fn text(v: &Value) -> Result<&str, String> {
    v.as_str().ok_or_else(|| format!("not a string: {v}"))
}

fn list<'a>(v: &'a Value, key: &str) -> Result<&'a [Value], String> {
    field(v, key)?.as_array().map(Vec::as_slice).ok_or_else(|| format!("`{key}` is not a list"))
}

fn nums(v: &Value, key: &str) -> Result<Vec<u32>, String> {
    list(v, key)?.iter().map(small).collect()
}

fn decl(kind: Kind, v: &Value, values: Vec<ExprId>) -> Result<Decl, String> {
    Ok(Decl { kind, name: num(v, "name")?, levels: nums(v, "levelParams")?, ty: num(v, "type")?, values })
}

fn pair(v: &Value) -> Result<(u32, u32), String> {
    match v.as_array().map(Vec::as_slice) {
        Some([a, b]) => Ok((small(a)?, small(b)?)),
        _ => Err(format!("not a pair: {v}")),
    }
}

fn rare(line: &[u8]) -> Result<Line, String> {
    let v: Value = serde_json::from_slice(line).map_err(|e| e.to_string())?;
    let object = v.as_object().ok_or("not an object")?;
    if object.contains_key("in") {
        let id = num(&v, "in")?;
        return if let Some(s) = object.get("str") {
            Ok(Line::Name { id, prefix: num(s, "pre")?, part: Part::Text(text(field(s, "str")?)?.into()) })
        } else {
            let n = field(&v, "num")?;
            Ok(Line::Name { id, prefix: num(n, "pre")?, part: Part::Number(field(n, "i")?.as_u64().ok_or("`i` is not a number")?) })
        };
    }
    let key = object.keys().find(|k| !matches!(k.as_str(), "ie" | "il")).ok_or("no kind")?.as_str();
    let b = &v[key];
    if object.contains_key("il") {
        let level = match key {
            "succ" => Level::Succ(small(b)?),
            "max" => pair(b).map(|(x, y)| Level::Max(x, y))?,
            "imax" => pair(b).map(|(x, y)| Level::Imax(x, y))?,
            "param" => Level::Param(small(b)?),
            _ => return Err(format!("unknown level `{key}`")),
        };
        return Ok(Line::Level { id: num(&v, "il")?, level });
    }
    if object.contains_key("ie") {
        let expr = match key {
            "app" => Expr::App { fun: num(b, "fn")?, arg: num(b, "arg")? },
            "lam" => Expr::Lam { ty: num(b, "type")?, body: num(b, "body")? },
            "forallE" => Expr::Pi { ty: num(b, "type")?, body: num(b, "body")? },
            "letE" => Expr::Let { ty: num(b, "type")?, value: num(b, "value")?, body: num(b, "body")? },
            "bvar" => Expr::Var(small(b)?),
            "sort" => Expr::Sort(small(b)?),
            "const" => Expr::Const { name: num(b, "name")?, levels: nums(b, "us")? },
            "proj" => Expr::Proj { structure: num(b, "typeName")?, index: num(b, "idx")?, of: num(b, "struct")? },
            "natVal" => Expr::Nat(text(b)?.into()),
            "strVal" => Expr::Str(text(b)?.into()),
            _ => return Err(format!("unknown term `{key}`")),
        };
        return Ok(Line::Expr { id: num(&v, "ie")?, expr });
    }
    Ok(match key {
        "meta" => Line::Meta(field(field(b, "format")?, "version")?.as_str().unwrap_or("?").to_string()),
        "thm" => Line::Decls(vec![decl(Kind::Theorem, b, vec![num(b, "value")?])?]),
        "def" => Line::Decls(vec![decl(Kind::Def, b, vec![num(b, "value")?])?]),
        "opaque" => Line::Decls(vec![decl(Kind::Opaque, b, vec![num(b, "value")?])?]),
        "axiom" => Line::Decls(vec![decl(Kind::Axiom, b, vec![])?]),
        "quot" => Line::Decls(vec![decl(Kind::Quot, b, vec![])?]),
        "inductive" => {
            let types = list(b, "types")?.iter().map(|t| decl(Kind::Inductive, t, vec![]));
            let ctors = list(b, "ctors")?.iter().map(|t| decl(Kind::Ctor, t, vec![]));
            let recs = list(b, "recs")?.iter().map(|t| decl(Kind::Rec, t, list(t, "rules")?.iter().map(|r| num(r, "rhs")).collect::<Result<_, _>>()?));
            Line::Decls(types.chain(ctors).chain(recs).collect::<Result<_, _>>()?)
        }
        _ => return Err(format!("unknown line `{key}`")),
    })
}

pub fn parse(line: &[u8]) -> Result<Line, String> {
    frequent(line).map_or_else(|| rare(line), Ok)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_readers_agree() {
        for line in [
            &br#"{"app":{"arg":5,"fn":4},"ie":6}"#[..],
            br#"{"forallE":{"binderInfo":"implicit","body":10,"name":3,"type":0},"ie":11}"#,
            br#"{"ie":35,"lam":{"binderInfo":"default","body":34,"name":6,"type":5}}"#,
            br#"{"const":{"name":4,"us":[1,2]},"ie":18}"#,
            br#"{"const":{"name":4,"us":[]},"ie":18}"#,
            br#"{"in":25,"num":{"i":0,"pre":24}}"#,
        ] {
            let show = |l: Line| match l {
                Line::Expr { id, expr: Expr::App { fun, arg } } => vec![0, id, fun, arg],
                Line::Expr { id, expr: Expr::Pi { ty, body } } => vec![1, id, ty, body],
                Line::Expr { id, expr: Expr::Lam { ty, body } } => vec![2, id, ty, body],
                Line::Expr { id, expr: Expr::Const { name, levels } } => [vec![3, id, name], levels].concat(),
                Line::Name { id, prefix, part: Part::Number(n) } => vec![4, id, prefix, n as u32],
                _ => vec![],
            };
            let fast = frequent(line).map(show);
            assert!(fast.as_ref().is_some_and(|f| !f.is_empty()));
            assert_eq!(fast, rare(line).ok().map(show));
        }
        assert!(parse(br#"{"app":{"arg":5,"fn":99999999999},"ie":6}"#).is_err());
        assert!(parse(br#"{"app":{"arg":5,"fn"#).is_err());
    }
}
