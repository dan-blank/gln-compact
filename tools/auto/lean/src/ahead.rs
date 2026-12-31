//! Before anything is compiled: a new text that names a declaration from a file which its own file does not import. The import comes in if
//! that makes no circle; else the edit, with all that needs it, is left alone.
use crate::{direct::Held, merge::{Found, Merge, Sees}, text::*, tree::Tree};
use auto_general::{Res, edit::Edit};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Leaves these edits out, with all that rests on them; `out` gets those, too.
pub fn without(found: &mut Found, out: &mut BTreeSet<String>) {
    // what an edit needs goes back with it
    let needs: HashMap<String, &Edit> = found.edits.iter().map(|e| (e.label(), e)).collect();
    let mut todo: Vec<String> = out.iter().cloned().collect();
    while let Some(l) = todo.pop() {
        for n in needs.get(&l).into_iter().flat_map(|e| &e.needs).filter(|n| needs.contains_key(*n)) {
            if out.insert(n.clone()) {
                let e = needs[n];
                found.held.push(Held { file: e.file.clone(), start: e.start, name: e.id.clone(), why: "it rests on a change that is left alone".into() });
                todo.push(n.clone());
            }
        }
    }
    found.edits.retain(|e| !out.contains(&e.label()));
    found.edits.iter_mut().for_each(|e| e.needs.retain(|n| !out.contains(n)));
    found.merges.retain(|l, _| !out.contains(l));
}

pub fn check(tree: &Tree, found: &mut Found) -> Res {
    let (facts, modules) = (tree.facts()?, tree.modules());
    let of: HashMap<&str, &str> = modules.iter().map(|(m, f)| (f.as_str(), m.as_str())).collect();
    // a name that stands in two files says nothing
    let mut names = HashMap::<&str, Option<&str>>::new();
    for (m, f) in facts.iter().flat_map(|(m, fs)| fs.iter().map(move |f| (m.as_str(), f))) {
        names.entry(public(&f.n)).and_modify(|x| *x = None).or_insert(Some(m));
    }
    let mut sees = Sees::read(tree)?;
    let mut links: Vec<(usize, usize)> = found.merges.values().flat_map(|m| m.users.iter().map(|u| (sees.index[of[u.0.as_str()]], sees.index[&m.module]))).collect();
    links.sort();
    links.dedup();
    links.into_iter().for_each(|(a, b)| sees.add(a, b));
    let places: Vec<Vec<Named>> = found.edits.iter().map(|e| named(tree, e, found.merges.get(&e.label()), &names)).collect::<Res<_>>()?;
    let (first, mut out, mut new) = (Sees::read(tree)?, BTreeSet::<String>::new(), 0);
    for (e, asked) in found.edits.iter().zip(places) {
        let label = e.label();
        for (file, at, name, module) in asked {
            let (a, b) = (sees.index[of[file.as_str()]], sees.index[&module]);
            let brought = |m: &Merge| m.users.iter().any(|u| u.0 == file && (m.module == module || first.has(sees.index[&m.module], b)));
            if first.has(a, b) || found.merges.get(&label).is_some_and(brought) {
                continue;
            }
            if sees.has(b, a) {
                found.held.push(Held { file: e.file.clone(), start: e.start, name: e.id.clone(), why: format!("its new text names something from a file that cannot be imported there (a circle): {name}") });
                out.insert(label.clone());
                break;
            }
            sees.add(a, b);
            new += 1;
            found.merges.entry(label.clone()).or_insert_with(|| Merge { module: module.clone(), ..Default::default() }).more.push((file, at, module));
        }
    }
    without(found, &mut out);
    if new + out.len() > 0 {
        println!("before compiling: {new} imports for names in new texts; {} changes left alone, a circle", out.len());
    }
    Ok(())
}

/// File, byte, name, its module.
type Named = (String, usize, String, String);

/// The names with a dot that the new texts of an edit bring.
fn named(tree: &Tree, e: &Edit, merge: Option<&Merge>, names: &HashMap<&str, Option<&str>>) -> Res<Vec<Named>> {
    let mut out = BTreeMap::new();
    let mut texts: Vec<(&str, usize, usize, String)> = vec![(&e.file, e.start, e.end, e.put.clone())];
    texts.extend(e.also.iter().map(|p| (p.file.as_str(), p.start, p.end, p.put.clone())));
    texts.extend(merge.iter().flat_map(|m| &m.short).map(|s| (s.file.as_str(), s.place, s.place, s.line.trim().strip_prefix("open ").and_then(|l| l.strip_suffix(')')).map_or(String::new(), |l| l.replace(" (", ".")))));
    for (file, start, end, put) in texts.into_iter().filter(|t| t.3.contains('.')) {
        let old = if start < end { tree.read(file)?[start..end].to_string() } else { String::new() };
        let had: BTreeSet<&str> = tokens(&old).collect();
        for t in tokens(&put).filter(|t| !had.contains(t)) {
            if let Some((n, m)) = prefixes(t.trim_start_matches("_root_.")).filter(|n| n.contains('.')).find_map(|n| Some((n, names.get(n)?))) {
                if let Some(m) = m {
                    out.entry((file.to_string(), m.to_string())).or_insert((start, n.to_string()));
                }
            }
        }
    }
    Ok(out.into_iter().map(|((f, m), (at, n))| (f, at, n, m)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merge::{link, missing};
    use auto_general::{edit::Place, rounds::Run, store::Store};
    use serde_json::json;
    use std::fs;

    /// User imports Base, High imports User, Low imports nothing. `NAME.lean` declares `N.name`.
    fn tree(name: &str) -> Tree {
        let at = format!("{}/ahead-{name}-{}", std::env::temp_dir().display(), std::process::id());
        for d in ["src/T", "state/facts", "build/log"] {
            fs::create_dir_all(format!("{at}/{d}")).unwrap();
        }
        let config = json!({"tree": format!("{at}/src"), "src": ".", "libs": ["T"], "direct": {"builder": "", "out": format!("{at}/build"), "lean": "", "block": "", "whole": ""}});
        fs::write(format!("{at}/state/config.json"), config.to_string()).unwrap();
        for (m, imports) in [("Base", ""), ("Low", ""), ("User", "import T.Base\n"), ("High", "import T.User\n")] {
            fs::write(format!("{at}/src/T/{m}.lean"), format!("{imports}theorem N.{} : True := trivial\ntheorem other : True := trivial\n", m.to_lowercase())).unwrap();
            fs::write(format!("{at}/build/log/T.{m}.key"), "k").unwrap();
        }
        let tree = Tree::open(&format!("{at}/state")).unwrap();
        for m in ["Base", "Low", "User", "High"] {
            let module = format!("T.{m}");
            let fact = json!([{"n": format!("N.{}", m.to_lowercase()), "k": "theorem", "r": null, "t": "", "v": "", "s": 0, "p": 0, "u": [], "i": false, "d": false, "x": false}]);
            // the hash that `facts` asks for: the bytes of the key, and which program wrote them
            Store(format!("{}/facts", tree.state)).put(&module, &format!("6b {}", crate::tree::facts_program()), &fact).unwrap();
        }
        tree
    }

    /// The last line of the file gets a proof that names `name`.
    fn edit(tree: &Tree, module: &str, name: &str) -> Edit {
        let file = format!("T/{module}.lean");
        let text = tree.read(&file).unwrap();
        let start = text.rfind("trivial").unwrap();
        Edit { put: name.into(), id: format!("{module} names {name}"), end: start + "trivial".len(), start, file, ..Default::default() }
    }

    fn found(tree: &Tree, edits: Vec<Edit>) -> Found {
        let mut found = Found { edits, ..Default::default() };
        check(tree, &mut found).unwrap();
        fs::remove_dir_all(tree.state.strip_suffix("/state").unwrap()).unwrap();
        found
    }

    fn ids(found: &Found) -> Vec<&str> {
        found.edits.iter().map(|e| e.id.as_str()).collect()
    }

    #[test]
    fn an_import_comes_in() {
        let t = tree("in");
        let imports = t.imports().unwrap();
        let mut f = found(&t, vec![edit(&t, "User", "N.low"), edit(&t, "High", "N.base")]);
        assert_eq!((ids(&f), f.held.len()), (vec!["User names N.low", "High names N.base"], 0));
        let mut run = Run::default();
        run.edits = std::mem::take(&mut f.edits);
        let asked = link(&f.merges, &mut run, &[]);
        // High sees Base through User: it asks for nothing
        assert_eq!(asked.keys().collect::<Vec<_>>(), ["T/User.lean"]);
        assert_eq!(missing(&imports, "T.User", asked["T/User.lean"].clone()), ["T.Low"]);
    }

    #[test]
    fn a_circle_is_left_alone() {
        let t = tree("circle");
        let on = edit(&t, "Base", "N.base");
        let mut circle = edit(&t, "User", "N.high");
        circle.needs = vec![on.label()];
        let f = found(&t, vec![circle, on, edit(&t, "Low", "N.base")]);
        assert_eq!(ids(&f), ["Low names N.base"]);
        assert_eq!(f.held.iter().map(|h| h.why.contains("a circle")).collect::<Vec<_>>(), [true, false]);
        assert!(!f.merges.keys().any(|k| k.contains("User")));
    }

    #[test]
    fn a_circle_of_two_new_imports() {
        let t = tree("two");
        // an `also` place counts like the edit itself
        let mut second = edit(&t, "Low", "trivial");
        second.also = vec![Place { file: "T/Low.lean".into(), start: 0, end: 0, put: "example := N.user\n".into() }];
        let f = found(&t, vec![edit(&t, "User", "N.low"), second]);
        assert_eq!(ids(&f), ["User names N.low"]);
    }
}
