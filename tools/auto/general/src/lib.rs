//! Many small edits in a project with nobody in the loop: make them all, compile, take back what fails, keep a record.
//! Nothing in this crate knows what language the project is written in; that is for the crate that uses it.
pub mod edit;
pub mod record;
pub mod rounds;
pub mod settings;
pub mod store;
pub mod watch;

pub type Res<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// For bwrap: the folders that what is compiled must not read are empty in the sandbox. HIDE names them, as for build.py.
pub fn hide() -> Vec<String> {
    let home = std::env::var("HOME").unwrap_or_default();
    let all = std::env::var("HIDE").ok().filter(|h| !h.is_empty()).unwrap_or_else(|| [".ssh", ".gnupg", ".aws", ".claude"].map(|d| format!("{home}/{d}")).join(":"));
    all.split(':').filter(|d| std::path::Path::new(d).is_dir()).flat_map(|d| ["--tmpfs".to_string(), d.to_string()]).collect()
}

/// A line on the screen, with the time of day (UTC).
pub fn say(text: impl std::fmt::Display) {
    let s = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs() % 86400);
    println!("{:02}:{:02}:{:02} {text}", s / 3600, s / 60 % 60, s % 60);
}

/// "Not reached from what is kept": `uses[i]` are the things that `i` uses; the answer is true for what no kept thing reaches.
pub fn unreached<'a, I: IntoIterator<Item = &'a usize>>(kept: Vec<usize>, count: usize, uses: impl Fn(usize) -> I) -> Vec<bool> {
    let (mut dead, mut todo) = (vec![true; count], kept);
    while let Some(i) = todo.pop() {
        if std::mem::replace(&mut dead[i], false) {
            todo.extend(uses(i));
        }
    }
    dead
}
