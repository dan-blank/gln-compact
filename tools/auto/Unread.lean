/-! Which arguments nobody reads, for `lean/src/assume.rs`; put behind the imports by `tree.rs`, with `FACTS_IN`, `FACTS_ROOTS` as in `Facts.lean`
and `UNREAD_OUT` (written: one JSON object per theorem and line, for other declarations without `r` and `d`).
`n` name; `a` its arguments: `n` name, `b` bracket, `t` type as Lean prints it, `h` the constant at its head, `r` read (by the proof, or by
the end of the statement), `i` the arguments whose types name it, `d` the pairs [theorem of ours, argument] it is only handed to;
`p` the pairs [theorem of ours, number] applied to only so many arguments: from there on they must stay. -/
open Lean Meta

structure Reads where
  seen : Std.HashSet Expr := {}
  read : Std.HashSet FVarId := {}
  /-- (argument of the reader, the theorem it goes to, the place there). -/
  handed : Array (FVarId × Name × Nat) := #[]
  short : Array (Name × Nat) := #[]

/-- Walks through a proof; what is handed to a theorem of ours is not read yet. `arity`: the number of its arguments. -/
partial def reads (arity : Name → Option Nat) (e : Expr) : StateM Reads Unit := do
  if !e.hasFVar || (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  match e with
  | .fvar f => modify fun s => { s with read := s.read.insert f }
  | .app .. =>
    let f := e.getAppFn
    let n? := f.constName?.bind arity
    reads arity f
    let mut j := 0
    for a in e.getAppArgs do
      if j < n?.getD 0 then
        -- what stands in the argument is needed only if the argument is
        for x in (Lean.collectFVars {} a).fvarIds do
          modify fun s => { s with handed := s.handed.push (x, f.constName!, j) }
      else reads arity a
      j := j + 1
  | .lam _ d b _ | .forallE _ d b _ => reads arity d; reads arity b
  | .letE _ t v b _ => reads arity t; reads arity v; reads arity b
  | .mdata _ b | .proj _ _ b => reads arity b
  | _ => pure ()

/-- The theorems of ours that get too few arguments. -/
partial def shorts (arity : Name → Option Nat) (e : Expr) : StateM Reads Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  match e with
  | .app .. | .const .. =>
    let (f, args) := (e.getAppFn, e.getAppArgs)
    if let some c := f.constName? then
      if args.size < (arity c).getD 0 then modify fun s => { s with short := s.short.push (c, args.size) }
    else shorts arity f
    args.forM (shorts arity)
  | .lam _ d b _ | .forallE _ d b _ => shorts arity d; shorts arity b
  | .letE _ t v b _ => shorts arity t; shorts arity v; shorts arity b
  | .mdata _ b | .proj _ _ b => shorts arity b
  | _ => pure ()

set_option maxHeartbeats 0 in
set_option pp.funBinderTypes true in
run_meta do
  let env ← getEnv
  let some src ← IO.getEnv "FACTS_IN" | throwError "FACTS_IN is not set"
  let some out ← IO.getEnv "UNREAD_OUT" | throwError "UNREAD_OUT is not set"
  let asked := (← IO.FS.lines src).toList.map String.toName
  let mut arity : Std.HashMap Name Nat := {}
  for m in asked do
    let some i := env.getModuleIdx? m | throwError "not imported: {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      if let some (.thmInfo t) := env.find? n then
        arity := arity.insert n (min t.type.getNumHeadForalls t.value.getNumHeadLambdas)
  let h ← IO.FS.Handle.mk out .write
  let all := arity
  for m in asked do
    let some i := env.getModuleIdx? m | continue
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some ci := env.find? n | continue
      -- also those that Lean made (`_proof_1`): what is handed to one that is missing here would pass for unread
      if ci matches .ctorInfo _ | .recInfo _ then continue
      let k := all[n]?.getD ci.type.getNumHeadForalls
      let row ← forallBoundedTelescope ci.type k fun xs last => do
        let types ← xs.mapM (inferType ·)
        let mut fields := #[("n", toJson n)]
        let mut s : Reads := {}
        if let some v := ci.value? (allowOpaque := true) then
          s := ((shorts all.get? v).run {}).run.2
        if let .thmInfo t := ci then
          s := ((reads all.get? (t.value.beta xs)).run { s with seen := {} }).run.2
          s := ((reads (fun _ => none) last).run { s with seen := {} }).run.2
        fields := fields.push ("p", toJson (s.short.map fun x => toJson [toJson x.1, toJson x.2]))
        let args ← xs.mapIdxM fun j x => do
          let d ← x.fvarId!.getDecl
          let bracket := match d.binderInfo with | .default => "(" | .implicit => "{" | .strictImplicit => "⦃" | .instImplicit => "["
          let shown ← if d.binderInfo.isInstImplicit then (toString ·) <$> ppExpr types[j]! else pure ""
          let base := [("n", toJson d.userName.eraseMacroScopes), ("b", toJson bracket), ("t", toJson shown)]
          let into := (List.range xs.size).filter fun i => types[i]!.containsFVar x.fvarId!
          let base := base ++ [("h", toJson (types[j]!.getForallBody.getAppFn.constName?.getD .anonymous)), ("i", toJson into)]
          unless ci matches .thmInfo _ do return Json.mkObj base
          let handed := (s.handed.filter (·.1 == x.fvarId!)).map fun y => (y.2.1, y.2.2)
          let handed := handed.foldl (init := (#[] : Array (Name × Nat))) fun a y => if a.contains y then a else a.push y
          return Json.mkObj (base ++ [("r", toJson (s.read.contains x.fvarId!)), ("d", toJson (handed.map fun y => toJson [toJson y.1, toJson y.2]))])
        return Json.mkObj (fields.push ("a", toJson args)).toList
      h.putStrLn row.compress
  h.flush
