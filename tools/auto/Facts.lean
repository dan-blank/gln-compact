/-! What the compiled files know about each declaration, for `tool/auto/lean/src/tree.rs`, which puts the imports above this text and
sets `FACTS_IN` (the modules asked for, one per line) and `FACTS_OUT` (written: one JSON object per constant and line):
`m` module, `n` name, `k` kind, `r` source range (null: generated without one), `t` hash of the statement, `v` hash of the
value of a definition (0 for a theorem), `s` and `p` the distinct subterms of the statement and of the value or proof,
`u` the constants of the project cited, `i` it is an instance, `d` it holds by definition
(`@[defeq]`, which Lean also gives by itself: `simp` and `dsimp` use such a lemma without a trace in the finished proof), `x` it uses `sorry` directly,
`b` the names of the arguments (`{`, `⦃`, `[` behind those that are not explicit), `l` those of the universes,
`c` what it says, without the proofs that stand in it: first a hash of the statement (of a definition: with the value), then one for each
assumption, `w` the constants of the project in that, `y` it is a notation or macro: what that means is in the statements that use it. -/
open Lean Meta

/-- Names of the arguments, with a bracket behind those that are not explicit. -/
def binders : Expr → List String
  | .forallE n _ b i =>
    (n.eraseMacroScopes.toString ++ (match i with | .default => "" | .implicit => "{" | .strictImplicit => "⦃" | .instImplicit => "[")) :: binders b
  | .mdata _ b => binders b
  | _ => []

/-- Distinct subterms of `e`: equal ones are made one object first, then the objects are counted. -/
def distinct (e : Expr) : IO Nat := (ShareCommon.shareCommon' e).numObjs

/-- Which arguments of a constant are proofs. -/
def proofs (n : Name) : StateRefT (NameMap (Array Bool)) MetaM (Array Bool) := do
  if let some m := (← get).find? n then return m
  let m ← (do forallTelescope (← getConstInfo n).type fun xs _ => xs.mapM fun x => isProof x : MetaM _)
  modify (·.insert n m)
  return m

/-- Without the arguments that are proofs: one that needs fewer of them is still the same. -/
partial def core (e : Expr) : StateRefT (Std.HashMap Expr Expr) (StateRefT (NameMap (Array Bool)) MetaM) Expr := do
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .app .. => do
      let (f, args) := (e.getAppFn, e.getAppArgs)
      let mask ← if let .const n _ := f then proofs n else pure #[]
      let mut r ← core f
      for a in args, i in [0:args.size] do
        unless mask.getD i false do r := .app r (← core a)
      pure r
    | .mdata _ b => core b
    | .lam n t b i => return .lam n (← core t) (← core b) i
    | .forallE n t b i => return .forallE n (← core t) (← core b) i
    | .letE n t v b i => return .letE n (← core t) (← core v) (← core b) i
    | .proj n i b => return .proj n i (← core b)
    | e => pure e
  modify (·.insert e r)
  return r

/-- Private names without their folder. -/
def withoutFolder (e : Expr) : Expr :=
  e.replace fun | .const n l => if isPrivateName n then some (.const (privateToUserName n) l) else none | _ => none

/-- `c` and the expressions it stands for. An argument that only assumptions are about counts as one. The hash leaves out the folder in private names;
the expressions keep it: a private constant is known by its whole name only. -/
def meaning (e : Expr) (isValue : Bool) : StateRefT (NameMap (Array Bool)) MetaM (List UInt64 × List Expr) := do
  let all := (if isValue then lambdaTelescope e else forallTelescope e)
  let (types, body) ← all fun xs body => do
    let run (e : Expr) := (core e).run' {}
    let types ← xs.mapM fun x => do return (x, ← run (← inferType x), ← isProof x)
    return (types, ← run body)
  let mut kept : List (Expr × Expr) := []
  let mut free : List Expr := []
  let mut about := body
  for (x, t, p) in types.reverse do
    if !p && about.containsFVar x.fvarId! then
      kept := (x, t) :: kept
      about := .app about t
    else
      free := t :: free
  let names := kept.toArray.map (·.1)
  let new := names.mapIdx fun i _ => Expr.fvar ⟨.num `x i⟩
  -- an assumption can name such an argument
  let hash (e : Expr) := (((withoutFolder e).replaceFVars names new).replace fun | .fvar ⟨.num `x i⟩ => some (.fvar ⟨.num `x i⟩) | .fvar _ => some (.const `other []) | _ => none).hash
  let main := kept.foldl (fun h x => mixHash h (hash x.2)) (hash body)
  return (main :: free.map hash, body :: (kept.map (·.2) ++ free))

/-- A notation, or what Lean makes of one. -/
def isSyntax (type : Expr) : Bool :=
  [``ParserDescr, ``TrailingParserDescr, ``Macro, ``PrettyPrinter.Unexpander].any type.isConstOf

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let some src ← IO.getEnv "FACTS_IN" | throwError "FACTS_IN is not set"
  let some out ← IO.getEnv "FACTS_OUT" | throwError "FACTS_OUT is not set"
  let asked := (← IO.FS.lines src).toList.map String.toName
  let some roots ← IO.getEnv "FACTS_ROOTS" | throwError "FACTS_ROOTS is not set"
  let roots := (roots.splitOn ",").map String.toName
  let ours := env.header.moduleNames.map fun m => roots.contains m.getRoot
  let mine (n : Name) : Bool := match env.getModuleIdxFor? n with | some i => ours[i.toNat]! | none => false
  let h ← IO.FS.Handle.mk out .write
  let masks ← IO.mkRef {}
  for m in asked do
    let some i := env.getModuleIdx? m | throwError "not imported: {m}"
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom"
        | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"
      let value? := ci.value? (allowOpaque := true)
      let used := ci.getUsedConstantsAsSet
      let range := match ← findDeclarationRangesCore? n with
        | some r => toJson #[r.range.pos.line, r.range.pos.column, r.range.endPos.line, r.range.endPos.column]
        | none => Json.null
      let isDef := ci matches .defnInfo _
      let ((c, about), s) ← (do
        let (c, about) ← meaning ci.type false
        let some v := value?.filter fun _ => isDef | return (c, about)
        let (d, more) ← meaning v true
        return (match c with | h :: t => mixHash h (d.headD 0) :: t | [] => d, about ++ more)).run (← masks.get)
      masks.set s
      let w := (about.foldl (fun s e => e.getUsedConstantsAsSet.foldl (·.insert ·) s) ({} : NameSet)).toArray.filter mine
      h.putStrLn <| Json.compress <| Json.mkObj [("m", toJson m), ("n", toJson n), ("k", kind), ("r", range),
        ("t", toString ci.type.hash), ("v", if ci matches .thmInfo _ then "0" else toString ((value?.map (·.hash)).getD 0)),
        ("s", ← distinct ci.type), ("p", ← match value? with | some v => distinct v | none => pure 0),
        ("b", toJson (binders ci.type)), ("l", toJson (ci.levelParams.map toString)),
        ("u", toJson (used.toArray.filter mine)), ("i", ← isInstance n), ("d", defeqAttr.hasTag env n), ("x", used.contains ``sorryAx),
        ("c", toJson (c.map toString)), ("w", toJson w), ("y", isSyntax ci.type)]
  h.flush
