/-! Which classes in the statements of theorems could be weaker ones, for `lean/src/weaken.rs`; put behind the imports like `Unread.lean`.
`WEAKER_OUT`: one JSON object per find or failure: `n` theorem, `j` argument, `c` class now, `p` the weaker one (empty: none), `t` as Lean prints it,
`w` why none will do, `needs` the theorems of ours whose own weakening it rests on. `FACTS_KEEP`: names that must stay as they are.
A find is proved: statement and proof are written anew with the weaker class, every instance is searched again, and Lean's kernel checks the result.
What is left to the compile is whether the text of the proof still works. The weaker class is one that the class extends or has as a field; of those that
will do, the one that most declarations take as an argument, so never an exotic one, and never loose fields. -/
open Lean Meta

namespace Weaker

/-- A theorem as it would be: its new name, the arguments with another class. -/
structure New where
  name : Name
  changed : Array Nat

structure Context where
  /-- the theorems written anew so far -/
  done : NameMap New
  /-- old arguments whose class changes -/
  gone : Array FVarId
  /-- all other old arguments and the new ones -/
  old : Array Expr
  new : Array Expr

def classOf (env : Environment) (type : Expr) : Option Name :=
  type.getForallBody.getAppFn.constName?.filter (isClass env)

def short (e : Expr) : MetaM String := return String.ofList (((toString (← ppExpr e)).replace "\n" " ").toList.take 80)

/-- Searches the instances in `e` again where they came from an argument that is gone. Throws the class that is not to be had, `|` who asks. -/
partial def rewrite (c : Context) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let touched (e : Expr) := e.hasAnyFVar fun f => c.gone.contains f
  let again (e f : Expr) : MetaM (Option Expr) := do
    let type ← rewrite c (← inferType e)
    if let .some i ← trySynthInstance type then return some i
    if f.isFVar then throwError "{← short type}"
    return none
  let pre (e : Expr) : MetaM TransformStep := do
    let f := e.getAppFn
    match f with
    | .fvar x =>
      if c.gone.contains x then
        if let some i ← again e f then return .done i
      return .continue
    | .const n us =>
      if let some new := c.done.find? n then
        let args := e.getAppArgs
        let mut g := mkConst new.name us
        let mut t ← inferType g
        for h : j in [0:args.size] do
          t ← whnfCore t
          let .forallE _ d b _ := t | throwError "arguments of {n}"
          let a ← if new.changed.contains j then
              let .some i ← trySynthInstance d | throwError "{← short d}|{n}"
              pure i
            else rewrite c args[j]
          g := .app g a
          t := b.instantiate1 a
        return .done g
      unless touched e do return .continue
      let some i := env.find? n | return .continue
      if n.isInternalDetail then
        if let .thmInfo t := i then
          return .visit ((t.value.instantiateLevelParams t.levelParams us).beta e.getAppArgs)
      if e.isApp && (classOf env i.type).isSome then
        if let some i ← again e f then return .done i
      -- the same with the one who asks for it
      if let some a := e.getAppArgs.find? fun a => a.isFVar && c.gone.contains a.fvarId! then
        try discard <| rewrite c a catch x => throwError "{← x.toMessageData.toString}|{n}"
      return .continue
    | _ => return .continue
  transform (e.replaceFVars c.old c.new) (pre := pre)

/-- The theorem with the type of argument `j` replaced by `parent` of the arguments. -/
def anew (done : NameMap New) (type value : Expr) (arity j : Nat) (parent : Array Expr → Expr) : MetaM (Expr × Expr) :=
  lambdaBoundedTelescope value arity fun xs body => do
    let last ← instantiateForall type xs
    let rec go (i : Nat) (c : Context) (ys : Array Expr) : MetaM (Expr × Expr) := do
      if h : i < xs.size then
        let d ← xs[i].fvarId!.getDecl
        let t ← rewrite c (if i == j then parent xs else d.type)
        withLocalDecl d.userName d.binderInfo t fun y => do
          let c := if i == j then { c with gone := c.gone.push xs[i].fvarId! } else { c with old := c.old.push xs[i], new := c.new.push y }
          go (i + 1) c (ys.push y)
      else return (← mkForallFVars ys (← rewrite c last), ← mkLambdaFVars ys (← rewrite c body))
    termination_by xs.size - i
    go 0 { done, gone := #[], old := #[], new := #[] } #[]

/-- The classes above `x`: those it extends and those that are fields. -/
partial def above (x : Expr) : MetaM (Array (Name × Expr)) := do
  let env ← getEnv
  let mut out := #[]
  let mut todo := #[x]
  let same := (← inferType x).getAppArgs
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let y := todo.back!
    todo := todo.pop
    let t ← whnfR (← inferType y)
    let some c := t.getAppFn.constName? | continue
    unless isStructure env c do continue
    let fields := (getStructureFields env c).filterMap fun f => (getFieldInfo? env c f).map (·.projFn)
    for f in fields ++ (getStructureParentInfo env c).map (·.projFn) do
      let some i := env.find? f | continue
      let some p := classOf env i.type | continue
      if seen.contains p then continue
      let some z ← observing? (mkAppOptM f ((t.getAppArgs.map some).push (some y))) | continue
      let t ← instantiateMVars (← inferType z)
      if t.isForall then continue
      -- about the same things: `Subsingleton` of something built from them would be a loose field
      unless ← t.getAppArgs.allM fun a => return same.contains a || (← isClass? (← inferType a)).isSome do continue
      seen := seen.insert p
      out := out.push (p, t)
      todo := todo.push z
  return out

end Weaker

open Weaker in
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let some src ← IO.getEnv "FACTS_IN" | throwError "FACTS_IN is not set"
  let some out ← IO.getEnv "WEAKER_OUT" | throwError "WEAKER_OUT is not set"
  let some kept ← IO.getEnv "FACTS_KEEP" | throwError "FACTS_KEEP is not set"
  let keep : NameSet := (← IO.FS.lines kept).foldl (fun s l => s.insert l.toName) {}
  let asked := (← IO.FS.lines src).map String.toName
  let mut names := #[]
  for m in env.header.moduleNames do
    unless asked.contains m do continue
    let some i := env.getModuleIdx? m | continue
    names := names ++ env.header.moduleData[i.toNat]!.constNames
  let ours : NameSet := names.foldl (·.insert ·) {}
  -- how many declarations take a class as an argument
  let mut known : Std.HashMap Name Nat := {}
  for (_, i) in env.constants.map₁ do
    let mut t := i.type
    while t.isForall do
      if t.bindingInfo!.isInstImplicit then
        if let some c := t.bindingDomain!.getForallBody.getAppFn.constName? then known := known.insert c (known.getD c 0 + 1)
      t := t.bindingBody!
  let h ← IO.FS.Handle.mk out .write
  let mut done : NameMap New := {}
  let mut seen : NameSet := {}
  let mut todo := names.reverse.map (·, false)
  while !todo.isEmpty do
    let (n, ready) := todo.back!
    todo := todo.pop
    let some (.thmInfo t) := env.find? n | continue
    unless ready do
      if seen.contains n then continue
      seen := seen.insert n
      todo := todo.push (n, true)
      for u in t.value.getUsedConstants do
        if ours.contains u && !seen.contains u then todo := todo.push (u, false)
      continue
    if n.isInternalDetail || keep.contains n then continue
    let arity := min t.type.getNumHeadForalls t.value.getNumHeadLambdas
    let used := t.value.getUsedConstants.filter done.contains
    let mut (type, value) := (t.type, t.value)
    let mut changed := #[]
    let slots ← lambdaBoundedTelescope value arity fun xs _ => do
      let mut slots := #[]
      for h : j in [0:xs.size] do
        unless (← xs[j].fvarId!.getBinderInfo).isInstImplicit do continue
        let some c := (← inferType xs[j]).getAppFn.constName? | continue
        let up := (← above xs[j]).filter fun (p, t) => !t.containsFVar xs[j].fvarId! && (ours.contains p || 200 ≤ known.getD p 0)
        let up := up.qsort fun a b => known.getD b.1 0 < known.getD a.1 0
        unless up.isEmpty do
          slots := slots.push (j, c, ← up.mapM fun (p, t) => return (p, ← short t, ← mkLambdaFVars xs t))
      return slots
    for (j, c, up) in slots do
      let mut why := ""
      let mut found := none
      for (p, shown, f) in up do
        let name := n ++ .num `weaker j
        let r : Except String (Expr × Expr) ← tryCatchRuntimeEx (withCurrHeartbeats do
            withTheReader Core.Context (fun x => { x with maxHeartbeats := 200000000, options := x.options.set `maxHeartbeats 200000 }) do
              let new ← anew (if changed.isEmpty then done else done.erase n) type value arity j (f.beta ·)
              addDecl (.thmDecl { name, levelParams := t.levelParams, type := new.1, value := new.2 })
              return .ok new)
          fun x => return .error (← x.toMessageData.toString)
        match r with
        | .ok new =>
          (type, value) := new
          found := some (p, shown)
          break
        | .error x =>
          let text := String.ofList ((x.replace "\n" " ").toList.take 300)
          if why == "" then why := text
          -- the class itself is asked for: no weaker one will do
          if ((text.splitOn "|").head!.splitOn " ").head! == toString c then
            why := text
            break
      if found.isSome then changed := changed.push j
      let (p, shown) := found.getD (.anonymous, "")
      h.putStrLn (Json.mkObj [("n", toJson n), ("j", toJson j), ("c", toJson c), ("p", toJson (if p.isAnonymous then "" else toString p)), ("t", toJson shown),
        ("w", toJson (if found.isSome then "" else why)), ("needs", toJson used)]).compress
    if let some j := changed.back? then done := done.insert n { name := n ++ .num `weaker j, changed }
  h.flush
