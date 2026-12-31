//! A compiled file (.olean, Lean 4.34) as it lies on disk: objects, names, one hash per object over everything below it.
use std::collections::HashMap;
pub fn mix(h: u64) -> u64 { let h = h.wrapping_mul(0x9E3779B97F4A7C15); h ^ h >> 32 }
fn join(a: u64, b: u64) -> u64 { mix(a.rotate_left(23) ^ b.wrapping_mul(0xD6E8FEB86659FD93)).wrapping_add(b) }
pub struct Olean { d: Vec<u8>, parts: Vec<(u64, usize, usize)>, memo: HashMap<u64, u64> }   // parts: address, start and end in `d`. A file that begins with `module` has three (.olean, .olean.server, .olean.private); a later one points into the earlier ones
pub const HEAD: usize = 88;   // "olean", version, flags, Lean's version and commit, address
impl Olean {
    pub fn read(p: &str) -> Result<Olean, String> {
        let d = std::fs::read(p).map_err(|e| format!("{p}: {e}"))?;
        if d.len() < HEAD + 8 || &d[..5] != b"olean" || d[5] != 2 { return Err(format!("{p}: not an .olean of version 2")) }
        let mut o = Olean { d: vec![], parts: vec![], memo: HashMap::new() }; o.add(d);
        for e in [".server", ".private"] { if let Ok(d) = std::fs::read(format!("{p}{e}")) { if d.len() < HEAD + 8 || &d[..5] != b"olean" || d[5] != 2 { return Err(format!("{p}{e}: not an .olean of version 2")) } o.add(d) } }
        Ok(o)
    }
    fn add(&mut self, d: Vec<u8>) { let s = self.d.len(); assert!(s % 8 == 0); self.parts.push((u64::from_le_bytes(d[HEAD - 8..HEAD].try_into().unwrap()), s, s + d.len())); self.d.extend(d); while self.d.len() % 8 != 0 { self.d.push(0) } }
    fn w(&self, o: usize) -> u64 { u64::from_le_bytes(self.d[o..o + 8].try_into().unwrap()) }
    pub fn root(&self) -> u64 { self.w(HEAD) }
    /// what a file that begins with `module` shows, and what it shows to files that do not (they load the last part); of any other file the one root
    pub fn roots(&self) -> Vec<u64> { let n = self.parts.len(); self.parts.iter().enumerate().filter(|(i, _)| *i == 0 || i + 1 == n).map(|(_, p)| self.w(p.1 + HEAD)).collect() }
    fn at(&self, p: u64) -> usize { assert!(p & 7 == 0); for &(b, s, e) in &self.parts { let o = p.wrapping_sub(b) as usize; if o >= HEAD && o < e - s && o + 8 <= e - s { return s + o } } panic!("address outside the file") }
    pub fn boxed(p: u64) -> bool { p & 1 == 1 }
    pub fn tag(&self, p: u64) -> u8 { if p & 1 == 1 { return (p >> 1).min(255) as u8 } self.d[self.at(p) + 7] }
    pub fn fields(&self, p: u64) -> usize { if p & 1 == 1 { 0 } else { let o = self.at(p); if self.d[o + 7] <= 243 { self.d[o + 6] as usize } else { 0 } } }
    pub fn field(&self, p: u64, i: usize) -> u64 { assert!(i < self.fields(p)); self.w(self.at(p) + 8 + 8 * i) }
    /// what a task, thunk or reference holds
    pub fn behind(&self, p: u64) -> u64 { match self.w(self.at(p) + 8) { 0 => 1, q => q } }
    /// a plain byte behind the fields (a Bool of a structure)
    pub fn byte(&self, p: u64, i: usize) -> u8 { self.d[self.at(p) + 8 + 8 * self.fields(p) + i] }
    pub fn is_array(&self, p: u64) -> bool { p & 1 == 0 && self.tag(p) == 246 }
    pub fn len(&self, p: u64) -> usize { assert!(self.is_array(p)); self.w(self.at(p) + 8) as usize }
    pub fn get(&self, p: u64, i: usize) -> u64 { self.w(self.at(p) + 24 + 8 * i) }
    pub fn items(&self, p: u64) -> Vec<u64> { (0..self.len(p)).map(|i| self.get(p, i)).collect() }
    pub fn is_string(&self, p: u64) -> bool { p & 1 == 0 && self.tag(p) == 249 }
    pub fn string(&self, p: u64) -> &str { let o = self.at(p); let n = self.w(o + 8) as usize; std::str::from_utf8(&self.d[o + 32..o + 32 + n - 1]).unwrap() }
    /// Lean's own hash of a name; none: not a name (or the empty one)
    pub fn name_hash(&self, p: u64) -> Option<u64> { if self.is_name(p) { let o = self.at(p); Some(self.w(o + 24)) } else { None } }
    pub fn is_name(&self, p: u64) -> bool {
        if p & 1 == 1 { return false } let o = self.at(p); let (t, n, sz) = (self.d[o + 7], self.d[o + 6], u16::from_le_bytes([self.d[o + 4], self.d[o + 5]]));
        n == 2 && sz == 32 && (t == 1 && self.is_string(self.w(o + 16)) || t == 2 && !self.is_string(self.w(o + 16)) && self.w(o + 16) & 1 == 1) && { let q = self.w(o + 8); q == 1 || q != 0 && self.is_name(q) }
    }
    pub fn name(&self, p: u64) -> String { if p & 1 == 1 { return String::new() } let (a, b) = (self.name(self.field(p, 0)), self.field(p, 1)); let l = if self.tag(p) == 1 { self.string(b).to_string() } else { (b >> 1).to_string() }; if a.is_empty() { l } else { a + "." + &l } }
    /// a hash over the whole object: kind, plain bytes, all below
    pub fn hash(&mut self, p: u64) -> u64 {
        if p & 1 == 1 { return mix(p ^ 0x5bd1e995) } if let Some(&h) = self.memo.get(&p) { return h }
        let o = self.at(p); let t = self.d[o + 7]; let mut h = mix(t as u64 + 77);
        let bytes = |s: &Self, a: usize, b: usize, mut h: u64| { for c in s.d[a..b].chunks(8) { let mut x = [0; 8]; x[..c.len()].copy_from_slice(c); h = join(h, u64::from_le_bytes(x)) } h };
        match t {
            0..=243 => { let n = self.d[o + 6] as usize; let sz = u16::from_le_bytes([self.d[o + 4], self.d[o + 5]]) as usize; h = join(h, n as u64); for i in 0..n { let q = self.w(o + 8 + 8 * i); h = join(h, self.hash(q)) } h = bytes(self, o + 8 + 8 * n, o + sz, h) }
            246 => { let n = self.w(o + 8) as usize; h = join(h, n as u64); for i in 0..n { let q = self.w(o + 24 + 8 * i); h = join(h, self.hash(q)) } }
            248 => { let n = self.w(o + 8) as usize * (self.d[o + 6].max(1)) as usize; h = bytes(self, o + 24, o + 24 + n, join(h, n as u64)) }
            249 => { let n = self.w(o + 8) as usize; h = bytes(self, o + 32, o + 32 + n, join(h, n as u64)) }
            250 => { let n = i32::from_le_bytes(self.d[o + 12..o + 16].try_into().unwrap()); let k = n.unsigned_abs() as usize; let q = self.at(self.w(o + 16)); h = bytes(self, q, q + 8 * k, join(h, n as i64 as u64)) }
            247 | 244 | 251..=254 => { let q = self.w(o + 8); h = if q == 0 { h } else { join(h, self.hash(q)) } }
            _ => panic!("object of kind {t}"),
        }
        self.memo.insert(p, h); h
    }
}
