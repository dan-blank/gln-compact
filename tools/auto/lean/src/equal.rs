//! `dedup` from a table of equal statements over the whole repository (`equal` in config.json) instead of Same.lean: `members.tsv` of
//! tool/export. It says what is equal once everything below was merged, and which one should stay so that no merges together make a circle.
use crate::{blocks::Block, merge::Rest, text::*, tree::{Direct, Fact, Group, Tree}};
use auto_general::Res;
use std::{collections::{BTreeMap, HashMap}, fs};

const HEAD: &str = "class\trole\tcould stay\tkind\tfile\tfirst\tlast\tcode lines\tname\tstatus\tbecame equal through\tconstant";

/// Name of a constant, as the compiled files of the tree have it -> its class.
pub fn same(tree: &Tree, d: &Direct, path: &str, facts: &BTreeMap<String, Vec<Fact>>) -> Res<HashMap<String, Group>> {
    let modules = tree.modules();
    // a private name begins with the path of the file as it was compiled, so file and public name are the key
    let mut own: HashMap<(&str, &str), &str> = HashMap::new();
    facts.iter().for_each(|(m, fs)| own.extend(fs.iter().map(|f| ((modules[m].as_str(), public(&f.n)), f.n.as_str()))));
    let (mut out, mut gone) = (HashMap::new(), 0);
    let table = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let there: std::collections::HashSet<&str> = modules.values().map(String::as_str).collect();
    let mut lines = table.lines();
    if lines.next() != Some(HEAD) {
        return Err(format!("{path}: its columns are not {HEAD:?}").into());
    }
    for l in lines {
        let [class, role, could, _, file, _, _, _, _, _, through, name] = l.split('\t').collect::<Vec<_>>()[..] else { return Err(format!("{path}: {l}").into()) };
        let Some(n) = own.get(&(file, public(name))) else {
            gone += (d.here(file) && there.contains(file)) as usize;
            continue;
        };
        let rank = if matches!(role, "stays" | "frozen") { 0 } else { 2 - (could == "1") as u8 };
        let through = through.split(" | ").filter_map(|p| p.split_once(" -> ")).map(|(a, b)| (a.into(), b.into())).collect();
        out.insert(n.to_string(), Group { first: class.into(), planned: class.into(), rank, through });
        // `@[reassoc]` makes this from the statement alone
        if let Some(n) = own.get(&(file, format!("{}_assoc", public(name)).as_str())) {
            out.entry(n.to_string()).or_insert(Group { first: format!("{class}_assoc"), planned: format!("{class}_assoc"), rank, through: vec![] });
        }
    }
    println!("{gone} rows of the table name something that is gone from the text");
    Ok(out)
}

/// A private name begins with the path of the text as it was compiled, and Lean's answer is kept while the texts are the same: after a file was edited and
/// put back its names can have another path than in the facts. So file and public name are the key here, too.
pub fn as_facts(same: HashMap<String, Group>, facts: &BTreeMap<String, Vec<Fact>>) -> HashMap<String, Group> {
    let own: HashMap<(&str, &str), &str> = facts.iter().flat_map(|(m, fs)| fs.iter().filter(|f| f.n.starts_with("_private.")).map(move |f| ((m.as_str(), public(&f.n)), f.n.as_str()))).collect();
    let now = |n: &str| {
        let path = n.strip_prefix("_private.")?.split_once(".0.")?.0;
        let modules = std::iter::successors(Some(path), |p| p.split_once('.').map(|x| x.1));
        modules.filter(|m| facts.contains_key(*m)).find_map(|m| own.get(&(m, public(n)))).map(|x| x.to_string())
    };
    same.into_iter().map(|(n, g)| (now(&n).unwrap_or(n), g)).collect()
}

/// What became equal below, with the blocks.
pub fn rests(all: &[Block], same: &HashMap<String, Group>) -> HashMap<usize, Vec<Rest>> {
    // private: the module, as the table has it
    let key = |module: &str, n: &str| if n.starts_with("_private.") { format!("{module} {}", public(n)) } else { n.into() };
    let owner: HashMap<String, usize> = all.iter().enumerate().flat_map(|(i, b)| b.names.iter().map(move |n| (key(&b.module, n), i))).collect();
    let find = |n: &str| {
        let module = n.strip_prefix("_private.").and_then(|r| r.split_once(".0.")).map_or("", |x| x.0);
        prefixes(public(n)).find_map(|p| owner.get(&if module.is_empty() { p.to_string() } else { format!("{module} {p}") })).copied()
    };
    all.iter().enumerate().filter_map(|(i, b)| {
        let g = same.get(b.names.iter().min_by_key(|n| n.len())?)?;
        Some((i, g.through.iter().map(|(a, b)| ((a.clone(), find(a)), (b.clone(), find(b)))).collect()))
    }).collect()
}
