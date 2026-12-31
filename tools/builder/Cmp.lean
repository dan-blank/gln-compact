import Lean
open Lean
/-! Cmp LIBA LIBB LIST [ILEANA ILEANB]: for every constant of every file of LIST: is it in both, with the same statement, the same body (definitions) or proof (theorems)?
Prints a line per constant that is not the same, then the sums. A name of a private declaration from an old folder (path of the source tree in it) counts as the name without the path.
Also: attributes and other notes for users (extension entries, by number), and the .ilean files byte for byte. Exit code 1: something differs. -/
partial def nm (n : Name) : Name := match n with
  | .str .anonymous _ => n | .anonymous => n
  | _ => let c := n.components
    if c.head? == some `_private then match c.idxOf? `src with | some i => (c.drop (i+1)).foldl (fun a b => a ++ b) `_private | none => n else n
def ex (e : Expr) : Expr := e.replace fun | .const n l => (let m := nm n; if m == n then none else some (.const m l)) | _ => none
def kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo d => s!"def {d.safety == .safe} {match d.hints with | .opaque => "opaque" | .abbrev => "abbrev" | .regular n => s!"{n}"}" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
  | .inductInfo i => s!"inductive {i.numParams} {i.numIndices} {i.ctors.map nm}" | .ctorInfo c => s!"ctor {c.cidx} {c.numFields}" | .recInfo r => s!"rec {r.numMotives} {r.numMinors} {r.k}"
def rules (c : ConstantInfo) : List Expr := match c with | .recInfo r => r.rules.map (ex ·.rhs) | _ => []
structure N where
  files := 0
  absent := 0
  bad := 0
  thm := 0
  dfn := 0
  other := 0
  missing := 0
  type := 0
  body := 0
  proof := 0
  sorry_ := 0
  ileanBad := 0
unsafe def main (a : List String) : IO UInt32 := do
  let A := a[0]!; let B := a[1]!
  let mut n : N := {}
  let mut es : NameMap (Nat × Nat × Nat) := {}
  for l in (← IO.FS.lines a[2]!) do
    let p := (l.dropEnd 5).toString ++ ".olean"
    unless (← System.FilePath.pathExists s!"{A}/{p}") && (← System.FilePath.pathExists s!"{B}/{p}") do
      n := { n with absent := n.absent + 1 }; IO.println s!"file not in both: {l}"; continue
    let mut diff := #[]
    let priv (r q : String) : IO String := do let x := s!"{r}/{q}.private"; return if ← System.FilePath.pathExists x then x else s!"{r}/{q}"
    let parts (r : String) : IO ModuleData := do   -- a `module` file keeps its proofs in a part of its own
      let f := s!"{r}/{p}"; let x ← priv r p
      if x == f then return (← readModuleData f).1
      let d0 := (← readModuleData f).1; let ps ← readModuleDataParts #[f, f ++ ".server", x]; return ((ps.back?.map (·.1)).getD d0)
    let d ← parts A; let e ← parts B
    let m : Std.HashMap Name ConstantInfo := e.constants.foldl (fun m c => m.insert (nm c.name) c) {}
    let mine : NameSet := d.constants.foldl (fun s c => s.insert (nm c.name)) {}
    for c in e.constants do unless mine.contains (nm c.name) do n := { n with missing := n.missing + 1 }; diff := diff.push s!"only in B: {c.name}"
    for c in d.constants do
      n := if c.isTheorem then { n with thm := n.thm + 1 } else if c.isDefinition then { n with dfn := n.dfn + 1 } else { n with other := n.other + 1 }
      let some k := m[nm c.name]? | n := { n with missing := n.missing + 1 }; diff := diff.push s!"only in A: {c.name}"
      if ex c.type != ex k.type || c.levelParams != k.levelParams || kind c != kind k || rules c != rules k then n := { n with type := n.type + 1 }; diff := diff.push s!"statement: {c.name}"
      let v := (c.value? (allowOpaque := true)).map ex; let w := (k.value? (allowOpaque := true)).map ex
      if v != w then
        if c.isTheorem then n := { n with proof := n.proof + 1 }; diff := diff.push s!"proof: {c.name}"
        else n := { n with body := n.body + 1 }; diff := diff.push s!"body: {c.name}"
      if (w.map (·.hasSorry)).getD false != (v.map (·.hasSorry)).getD false then n := { n with sorry_ := n.sorry_ + 1 }; diff := diff.push s!"SORRY in one of them: {c.name}"
    let em : NameMap Nat := e.entries.foldl (fun m (n, x) => m.insert n x.size) {}
    for (x, y) in d.entries do
      let z := (em.find? x).getD 0
      if y.size != z then let (u, v, w) := (es.find? x).getD (0, 0, 0); es := es.insert x (u + 1, v + y.size, w + z)
    if let (some I, some J) := (a[3]?, a[4]?) then
      let q := (l.dropEnd 5).toString.replace "/" "." ++ ".ilean"
      if (← IO.FS.readFile s!"{I}/{q}") != (← IO.FS.readFile s!"{J}/{q}") then n := { n with ileanBad := n.ileanBad + 1 }; if n.ileanBad < 4 then IO.println s!"ilean: {l}"
    n := { n with files := n.files + 1, bad := n.bad + if diff.isEmpty then 0 else 1 }
    for x in diff do IO.println s!"{l}: {x}"
  IO.println s!"extensions with another number of entries (files, sum A, sum B): {es.toList.map fun (n, x) => s!"{n} {x}"}"
  IO.println s!"files {n.files}, not in both {n.absent}, with a difference {n.bad}, .ilean differs {n.ileanBad}; theorems {n.thm}, definitions {n.dfn}, other {n.other}; missing {n.missing}, other statement {n.type}, other body {n.body}, other proof {n.proof}, sorry in one {n.sorry_}"
  let d := n.missing + n.type + n.body + n.proof + n.sorry_ + n.absent
  IO.println (if n.files == 0 then "NOTHING COMPARED" else if d == 0 then "ALL THE SAME" else "NOT THE SAME")
  return if d == 0 && n.files > 0 then 0 else 1
