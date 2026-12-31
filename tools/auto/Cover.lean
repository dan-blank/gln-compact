/-! Which theorems are special cases of other theorems of the project, for `lean/src/cover.rs`; put behind the imports like `Unread.lean`.
`COVER_OUT`: one JSON object per pair: `n` the special one, `g` the general one, `t` a term that proves `n` (the arguments of `n` are called `cover0x`, `cover1x`, ..,
the general one `coverGx`), `c` it also elaborates where the statement is not known beforehand, `d` the argument that stands before the dot in `h.foo`.
`COVER_PAIRS`: only these pairs (special, tab, general), not all that fit.
With an empty `t` one premise was not found: `w` says which. The comparison is that of our finder `cover` (`coversBy`): conclusions unify with reducible unfolding only, and what is
left is an instance, a hypothesis, or a short proof from one. Lean's kernel checks each term. Read as general ones, too: both directions of `↔`, and the sides of `∧`. -/
open Lean Meta Elab

namespace Cover

def local? (s : String) : Name := .mkSimple s

partial def renamed (i : Nat) : Expr → Expr
  | .forallE _ d b bi => .forallE (local? s!"cover{i}x") d (renamed (i + 1) b) bi
  | .mdata _ b => renamed i b
  | e => e

/-- The statement read from a term about it: the text around the general one, and the function on proofs. -/
structure Way where
  name : Name
  /-- the text between the arguments and the last premise: `).mp`, .. -/
  after : String := ""
  deriving BEq

def Way.apply (w : Way) (proof : Expr) : MetaM (Option (Array Expr × Expr)) := do
  match w.after with
  | "" => return some (#[], proof)
  | ".mp" | ".mpr" =>
    let some (a, b) := (← whnfR (← inferType proof)).iff? | return none
    let h ← mkFreshExprMVar (if w.after == ".mp" then a else b)
    return some (#[h], ← mkAppM (if w.after == ".mp" then ``Iff.mp else ``Iff.mpr) #[proof, h])
  | _ => return some (#[], ← mkAppM (if w.after == ".1" then ``And.left else ``And.right) #[proof])

def bounded {α} (n : Nat) (x : MetaM (Option α)) : MetaM (Option α) :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) <| withCurrHeartbeats <| tryCatchRuntimeEx x fun _ => return none

/-- The text elaborated, without holes that Lean itself would complain about later. -/
def elab? (text : String) (type : Option Expr) : MetaM (Option Expr) := bounded 40000 do
  let .ok s := Parser.runParserCategory (← getEnv) `term text | return none
  let said ← Core.getMessageLog
  let e ← try Term.TermElabM.run' <| Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType s type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
    finally Core.setMessageLog said -- a proof that does not work is no error here
  if e.hasSorry || e.hasSyntheticSorry then return none
  return some e

/-- Short proofs of a premise: from a hypothesis, or from nothing. -/
def close (xs : Array Expr) (type : Expr) : MetaM (Option (Expr × String)) := do
  if type.hasExprMVar then return none
  let mut texts := #[]
  for x in xs do
    unless ← isProof x do continue
    let n := toString (← x.fvarId!.getUserName)
    texts := texts ++ #[s!"{n}.le", s!"{n}.ne", s!"{n}.ne'", s!"{n}.symm", s!"{n}.1", s!"{n}.2"]
  for t in texts ++ #["rfl", "le_rfl", "(by simp)", "(by omega)", "(by norm_num)"] do
    if let some e ← elab? t type then return some (e, t)
  return none

/-- `goal` from the general one: the term and its text, or the only premise that is missing. -/
def term? (w : Way) (us : List Name) (xs : Array Expr) (goal : Expr) : MetaM (Option (Expr × String × Bool) × String) :=
  approxDefEq <| withNewMCtxDepth do
    let ls ← us.mapM fun _ => mkFreshLevelMVar
    let (ms, bis, _) ← forallMetaTelescope ((← getConstInfo w.name).type.instantiateLevelParams us ls)
    let some (more, whole) ← observing? (do
        let some r ← w.apply (mkAppN (.const w.name ls) ms) | throwError ""
        return r) | return (none, "")
    unless ← withReducible (isDefEq (← inferType whole) goal) do return (none, "")
    let all := ms ++ more
    let bis := bis ++ more.map fun _ => .default
    let mut proofs : Std.HashMap Expr String := {}
    for known in [true, false] do
      for m in all, bi in bis do
        if ← m.mvarId!.isAssigned then continue
        let ty ← instantiateMVars (← inferType m)
        if known && ty.hasExprMVar then continue
        if bi.isInstImplicit then
          let some v ← synthInstance? ty | return (none, "")
          m.mvarId!.assign v
        else if ← isProp ty then
          if let some x ← xs.findM? fun x => do withReducible (isDefEq ty (← inferType x)) then m.mvarId!.assign x; continue
          if let some (e, t) ← close xs ty then m.mvarId!.assign e; proofs := proofs.insert m t; continue
          return (none, toString (← ppExpr ty))
    unless ← all.allM (·.mvarId!.isAssigned) do return (none, "")
    let value ← instantiateMVars whole
    -- the text: `_` where the rest decides
    let explicit (x : Expr) : MetaM Bool := do if xs.contains x then return (← x.fvarId!.getBinderInfo).isExplicit else return false
    let mut (args, full) := (#[], #[])
    for m in all, bi in bis do
      unless bi.isExplicit do continue
      let e := (← instantiateMVars m).headBeta
      if let some t := proofs[m]? then args := args.push t; full := full.push t; continue
      let t := (← ppExpr e).pretty 100000
      let t := if e.isFVar || (t.all fun c => c.isAlphanum || c == '.' || c == '_') then t else s!"({t})"
      full := full.push t
      args := args.push (if ← explicit e then t else "_")
    let text (args : Array String) :=
      let front := args.extract 0 (args.size - more.size)
      let head := String.join ("coverGx" :: front.toList.map (" " ++ ·))
      let head := if w.after == "" then head else if front.isEmpty then head ++ w.after else s!"({head}){w.after}"
      head ++ String.join ((args.extract (args.size - more.size) args.size).toList.map (" " ++ ·))
    let real (t : String) := t.replace "coverGx" s!"_root_.{privateToUserName w.name}"
    -- without the statement: what stays open is an argument that a call of the special one leaves open, too
    let alone (args : Array String) : MetaM Bool := do
      let some e ← elab? (real (text args)) none | return false
      let t ← instantiateMVars (← inferType e)
      let open_ := (← getMVars e) ++ (← getMVars t)
      unless ← withReducible (isDefEq t goal) do return false
      open_.allM fun m => do
        let v ← instantiateMVars (.mvar m)
        return v.isFVar || v.hasExprMVar || (← isClass? (← inferType v)).isSome
    let mut free ← alone args
    if !free then
      -- one more argument written out, or all of them
      for i in [0:args.size] do
        if args[i]! == "_" && full[i]! != "_" && !free then
          if ← alone (args.set! i full[i]!) then args := args.set! i full[i]!; free := true
      if !free then
        if ← alone full then args := full; free := true
    if !free && (← elab? (real (text args)) goal).isNone then args := full
    if !free && (← elab? (real (text args)) goal).isNone then return (none, "")
    return (some (value, text args, free), "")

end Cover

open Cover in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let env ← getEnv
  let some src ← IO.getEnv "FACTS_IN" | throwError "FACTS_IN is not set"
  let some out ← IO.getEnv "COVER_OUT" | throwError "COVER_OUT is not set"
  let mut names := #[]
  for m in (← IO.FS.lines src).map String.toName do
    let some i := env.getModuleIdx? m | continue
    for n in env.header.moduleData[i.toNat]!.constNames do
      if let some (.thmInfo _) := env.find? n then
        unless n.isInternalDetail || (← findDeclarationRanges? n).isNone do names := names.push n
  let mut tree : DiscrTree Way := {}
  let mut listed : Std.HashMap String (Array Way) := {}
  let given ← IO.getEnv "COVER_PAIRS"
  if let some file := given then
    let known : Std.HashMap String Name := names.foldl (fun m n => m.insert (toString n) n) {}
    for l in ← IO.FS.lines file do
      let [a, b] := l.splitOn "\t" | continue
      if let some g := known[b]? then listed := listed.insert a ((listed.getD a #[]).push { name := g })
    names := names.filter fun n => listed.contains (toString n)
  for n in if given.isSome then #[] else names do
    let type := (← getConstInfo n).type
    -- about variables only: an instance of it says nothing
    if type.getUsedConstants.all (· == ``Eq) then continue
    for after in ["", ".mp", ".mpr", ".1", ".2"] do
      let w : Way := { name := n, after }
      let key ← bounded 20000 <| withReducible do
        let ls := (← getConstInfo n).levelParams.map Level.param
        let (ms, _, _) ← forallMetaTelescope type
        let some (_, e) ← w.apply (mkAppN (.const n ls) ms) | return none
        return some (← DiscrTree.mkPath (← inferType e))
      if let some k := key then
        if k.size > 0 && k[0]! != .star then tree := tree.insertKeyValue k w
  let h ← IO.FS.Handle.mk out .write
  for n in names do
    let i ← getConstInfo n
    let type := renamed 0 i.type
    let rows ← bounded 4000000 <| forallTelescope type fun xs goal => do
      let mut rows := #[]
      let dot ← xs.findIdxM? fun x => do
        return (← x.fvarId!.getBinderInfo).isExplicit && (← inferType x).getForallBody.getAppFn.constName? == some (privateToUserName n).getPrefix
      let found ← if given.isSome then pure (listed.getD (toString n) #[]) else withReducible (tree.getMatch goal)
      for w in found.qsort fun a b => a.after.length < b.after.length || (a.after.length == b.after.length && a.name.toString < b.name.toString) do
        if w.name == n || rows.any (fun (r : Name × Json) => r.1 == w.name) then continue
        let us := (← getConstInfo w.name).levelParams
        let some (r, miss) ← bounded 200000 (some <$> term? w us xs goal) | continue
        let base := [("n", toJson n), ("g", toJson w.name)]
        let some (value, text, free) := r |
          unless miss == "" do rows := rows.push (.anonymous, Json.mkObj (base ++ [("t", toJson ""), ("w", toJson (miss.replace "\n" " ")), ("c", toJson false)]))
          continue
        let saved ← getEnv
        let good ← bounded 400000 do
          addDecl (.thmDecl { name := n ++ `coverCheck, levelParams := i.levelParams, type, value := ← instantiateMVars (← mkLambdaFVars xs value) })
          return some ()
        setEnv saved
        if good.isNone then
          rows := rows.push (.anonymous, Json.mkObj (base ++ [("t", toJson ""), ("w", toJson "the kernel does not take the term"), ("c", toJson false)]))
          continue
        rows := rows.push (w.name, Json.mkObj (base ++ [("t", toJson text), ("w", toJson ""), ("c", toJson free), ("d", toJson dot)]))
      return some rows
    for (_, r) in rows.getD #[] do h.putStrLn r.compress
  h.flush
