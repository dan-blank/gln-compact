/-! Which declarations are the same, for `tool/auto/lean/src/tree.rs`, which puts the imports above this text and sets `SAME_OUT` (written: `name`, tab, `first`, tab,
`planned`) and `FACTS_ROOTS`. Two definitions are the same if type and value are equal once every constant in them is replaced by the first one that is the same as it;
two theorems, if their statements are. One pass from the bottom up finds all of them.
`first`: structures and inductive types are never the same, so Lean itself takes one for the other. `planned`: equal ones count as the same, which is true only after one of
them is deleted (`name_reader_breaks`). Names of arguments and brackets are not compared. -/
open Lean Meta

structure Same where
  first : Std.HashMap Name Name := {}
  keys : Std.HashMap Expr Name := {}
  planned : Bool

/-- `e` with every constant replaced by the first of its kind, without notes. A term in which nothing changes is not copied, and `replace` is compiled code:
a walk written here takes ten times as long. -/
partial def readAs (first : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (readAs first b)
    | .const n us => let m := first n; if m == n then none else some (.const m us)
    | .proj s i b => let m := first s; if m == s then none else some (.proj m i (readAs first b))
    | _ => none

partial def visit (mine : Name → Bool) (n : Name) : StateRefT Same MetaM Unit := do
  if !mine n || (← get).first.contains n then return
  let some ci := (← getEnv).find? n | return
  modify fun s => { s with first := s.first.insert n n } -- met again only inside an inductive type
  let put (kind : String) (parts : List Expr) (self : Name := .anonymous) : StateRefT Same MetaM Unit := do
    let us := (List.range ci.levelParams.length).map fun i => .param (.num `u i)
    let read (first : Std.HashMap Name Name) := parts.map fun e =>
      readAs (fun m => if m == self then `self else first.getD m m) (e.instantiateLevelParams ci.levelParams us)
    let key := mkAppN (.const (.mkSimple kind) (us.map fun _ => .zero)) (read (← get).first).toArray
    match (← get).keys[key]? with
    | some m => modify fun s => { s with first := s.first.insert n m }
    | none => modify fun s => { s with keys := s.keys.insert key n }
  let below (es : List Expr) := es.forM fun e => e.getUsedConstants.forM (visit mine)
  let as (m : Name) : StateRefT Same MetaM Unit := do modify (fun s => { s with first := s.first.erase n }); visit mine m; modify fun s => { s with first := s.first.insertIfNew n n }
  match ci with
  | .thmInfo t => below [t.type]; put "theorem" [t.type]
  | .defnInfo d => below [d.type, d.value]; put "def" [d.type, d.value]
  | .inductInfo i =>
    let parts := i.type :: (← i.ctors.mapM fun c => return (← getConstInfo c).type)
    below parts
    unless (← get).planned && i.all.length == 1 do return
    put s!"inductive {i.numParams}" parts n
    let m := (← get).first.getD n n
    unless m == n do
      let .inductInfo j ← getConstInfo m | return
      let pairs := (mkRecName n, mkRecName m) :: i.ctors.zip j.ctors
      modify fun s => { s with first := pairs.foldl (fun f p => f.insert p.1 p.2) s.first }
  | .ctorInfo c => as c.induct
  | .recInfo r => as r.getMajorInduct
  | _ => pure ()

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
run_meta do
  let env ← getEnv
  let some out ← IO.getEnv "SAME_OUT" | throwError "SAME_OUT is not set"
  let some roots ← IO.getEnv "FACTS_ROOTS" | throwError "FACTS_ROOTS is not set"
  let roots := (roots.splitOn ",").map String.toName
  let ours := env.header.moduleNames.map fun m => roots.contains m.getRoot
  let mine (n : Name) : Bool := match env.getModuleIdxFor? n with | some i => ours[i.toNat]! | none => false
  let pass (planned : Bool) (mine : Name → Bool) : MetaM (Std.HashMap Name Name) := do
    let act : StateRefT Same MetaM Unit := do
      for (own, data) in ours.zip env.header.moduleData do
        if own then data.constNames.forM (visit mine)
    return (← act.run { planned }).2.first
  let planned ← pass true mine
  -- what is alone even so is alone for Lean, too
  let several := planned.fold (fun s n m => if n == m then s else (s.insert n).insert m) ({} : NameSet)
  let first ← pass false several.contains
  let h ← IO.FS.Handle.mk out .write
  for (n, m) in planned do
    unless m == n && !several.contains n do h.putStrLn s!"{n}\t{first.getD n n}\t{m}"
  h.flush
