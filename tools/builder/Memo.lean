module
import all Lean.Meta.SynthInstance
import all Lean.ReducibilityAttrs
import all Lean.Data.Options
import all Lean.Environment
import all Lean.Data.PersistentHashMap
public import Lean
open Lean Meta
/-! One memory per file for instance searches (only for checks in between; the official Lean has the last word).
Lean 4.34.1 keeps the answers of `synthInstanceCore?` only until the environment changes, and its key holds the free variables, which are new in each declaration.
Here the question is closed first (Sebastian Ullrich's idea, lean4 #14316, #14369): its local variables become numbers, their types are part of the key.
An answer also knows which classes its search asked instances for (Leonardo de Moura's idea, #15889). It holds as long as nothing changed that this search could read (`fits`):
instances and local instances of a class it asked, and what is said about a constant that was there for both.
memo.c puts `synth` in the place of `synthInstanceCore?` and calls `note` before `mkGeneratorNode?`. MEMO=1: on. MEMO=2: count and compare only, every search is made (MEMO_LOG: one line per search). -/
namespace Memo

@[extern "memo_install"] opaque hook (f : USize) : BaseIO Bool
@[extern "memo_cpu"] opaque cpu : BaseIO UInt64   -- processor time of this thread, ns
@[extern "memo_enter"] opaque enter (d : UInt32) : BaseIO UInt32   -- adds d to the depth of searches in this thread, gives the old one. MEMO=2 counts all searches with it; MEMO=1 only those made to compare (`aside`)
@[extern "memo_tid"] opaque tid : BaseIO UInt32

/-- the classes the running search has asked instances for; none: no search is running in this thread. Gives the old one. -/
@[extern "memo_swap"] opaque swapAsked (a : Option (Array Name)) : BaseIO (Option (Array Name))

/-- asked for a class that is not known: then every instance counts -/
def every : Name := `_every

/-- a search inside this one was stopped (time, depth) and the stop became an ordinary error, which the unifier may take for `no` -/
def stopped : Name := `_stopped

def addAsked (ns : Array Name) : BaseIO Unit := do
  let some a ← swapAsked none | return
  discard (swapAsked (some (ns.foldl (fun a n => if a.contains n then a else a.push n) a)))

/-- the question without the variables of its declaration -/
structure Key where
  hash : UInt64
  bi : UInt64 := 7   -- kinds of the binders
  locals : Array Expr   -- types of the locals its text can reach, a `let` with its value; earlier locals as numbers
  type : Expr
  holes : Array Expr := #[]   -- the metavariables it can reach (read-only in a search): kind and type of each; of universes, whether the search may set them
  depth : Nat   -- as in Lean's own key
  cfg : UInt64   -- settings of the unifier; Lean's own key leaves them out
  exporting : Bool
instance : Hashable Key := ⟨Key.hash⟩
instance : BEq Key := ⟨fun a b => a.hash == b.hash && a.bi == b.bi && a.depth == b.depth && a.cfg == b.cfg && a.exporting == b.exporting && a.type == b.type && a.holes == b.holes && a.locals == b.locals⟩

/-- the local instances of some classes: the locals they can reach beyond those of the question, and of each its class and its place -/
structure Near where
  locals : Array Expr := #[]
  holes : Array Expr := #[]
  insts : Array (Name × Nat) := #[]
  bi : UInt64 := 7
  deriving BEq

/-- all that a search reads from the environment and that a file can change; compared as objects -/
structure World where
  inst : Instances
  red : SMap Name ReducibilityStatus
  redc : NameMap ReducibilityStatus
  cls : ClassState
  hint : UnificationHints
  opts : Options
  deriving Inhabited

structure Val where
  stuck : Bool := false   -- it stopped at an open place (`isDefEqStuck`): asked again with the same open places it stops again
  ans : Option AbstractMVarsResult   -- its locals as numbers too; `none`: there is no instance
  cost : Nat   -- heartbeats of the search, charged again at each use: a declaration that official Lean stops for time is stopped here too
  names : Nat := 0   -- fresh names the search took from the counter, charged again at each use: later names decide how hash tables fall, so what a tactic does next and which of its functions run
  room : Nat   -- how much deeper Lean could still go: with less room the search is made again
  asked : Array Name
  near : Near
  world : Nat
  env : Environment
  own : Array Name   -- constants of this file in the question: they must be the same objects, not only the same names (a step taken back can leave a name for something else)
  id : Nat

/-- what differs between two worlds -/
structure Diff where
  all : Bool := false   -- hints or options: nothing fits
  inst : Bool := false
  classes : Array Name := #[]   -- of the instances that differ
  names : Array Name := #[]   -- constants whose reducibility or class entry differs
  deriving Inhabited

structure File where
  worlds : Array World := #[]
  diffs : Std.HashMap (Nat × Nat) Diff := {}
  tab : Std.HashMap Key (Array Val) := {}
  n : Nat := 0
  hits : Nat := 0
  watched : Nat × Nat × UInt64 := (0, 0, 0)   -- of these hits searched again, of these different, ns
  named : Nat := 0   -- of these the same but for names of binders

initialize files : Std.Mutex (Std.HashMap Name File) ← Std.Mutex.new {}
initialize openQ : IO.Ref Bool ← IO.mkRef true   -- MEMO_OPEN=0: questions with open places are not remembered
initialize subQ : IO.Ref Bool ← IO.mkRef false   -- MEMO_SUB=1 with MEMO=2: count sub-goals
initialize mode : IO.Ref Nat ← IO.mkRef 0
initialize log : IO.Ref (Option IO.FS.Handle) ← IO.mkRef none

/-- options that only stop, show or lint -/
def idle (n : Name) : Bool := match n.getRoot with
  | `linter | `pp | `trace | `profiler | `diagnostics | `Elab | `internal | `weak | `warningAsError | `maxHeartbeats => true
  | `autoImplicit | `relaxedAutoImplicit | `quotPrecheck => true   -- read by the elaborator of names and binders only
  | _ => n == `backward.privateInPublic || n == `backward.privateInPublic.warn ||   -- read where names are resolved and declarations added
    n == `synthInstance.maxHeartbeats || n == `maxRecDepth   -- `cost` and `room` look after these two

unsafe def sameImpl (a b : World) : Bool := ptrEq a.inst b.inst && ptrEq a.red b.red && ptrEq a.redc b.redc && ptrEq a.cls b.cls && ptrEq a.hint b.hint && (ptrEq a.opts b.opts ||
  let f (o : Options) := (o.map.toList.filter fun (k, _) => !idle k)
  let x := f a.opts; let y := f b.opts
  x.length == y.length && (x.zip y).all fun ((a, u), (b, v)) => a == b && u == v)
@[implemented_by sameImpl] opaque World.same (a b : World) : Bool

section
variable {α β : Type} [BEq α]
/-- entries of two persistent maps that are not one object; shared parts are skipped -/
unsafe def allOf (a : PersistentHashMap.Node α β) (o : Array (α × β)) : Array (α × β) := match a with
  | .collision ks vs _ => (ks.zip vs).foldl (·.push ·) o
  | .entries es => es.foldl (init := o) fun o e => match e with | .entry k v => o.push (k, v) | .ref n => allOf n o | .null => o
unsafe def nodes (a b : PersistentHashMap.Node α β) (o : Array (α × β) × Array (α × β)) : Array (α × β) × Array (α × β) :=
  if ptrEq a b then o else match a, b with
  | .entries x, .entries y => Id.run do
    let mut o := o
    for h : i in [0:x.size] do
      match x[i], y[i]? with
      | .ref n, some (.ref m) => o := nodes n m o
      | e, f =>
        if let some f := f then if ptrEq e f then continue
        o := (allOf (.entries #[e]) o.1, match f with | some f => allOf (.entries #[f]) o.2 | none => o.2)
    return o
  | _, _ => (allOf a o.1, allOf b o.2)
/-- what is in one map and not, or otherwise, in the other -/
unsafe def differ [Hashable α] (same : β → β → Bool) (a b : PHashMap α β) : Array (α × β) :=
  let (x, y) := nodes a.root b.root (#[], #[])
  let miss (x y : Array (α × β)) := x.filter fun (k, v) => !y.any fun (k', v') => k == k' && same v v'
  miss x y ++ miss y x
end

/-- the values of a tree with their place in it -/
partial def trieVals (t : DiscrTree.Trie InstanceEntry) (o : Array InstanceEntry) : Array InstanceEntry := match t with
  | .node vs cs => cs.foldl (fun o (_, t) => trieVals t o) (o ++ vs)

def optsOf (o : Options) : List (Name × DataValue) := o.map.toList.filter fun (k, _) => !idle k

unsafe def diffImpl (a b : World) : Diff := Id.run do
  let oa := optsOf a.opts; let ob := optsOf b.opts
  unless ptrEq a.hint b.hint && oa.length == ob.length && (oa.zip ob).all (fun ((a, u), (b, v)) => a == b && u == v) do return { all := true }
  let mut d : Diff := {}
  unless ptrEq a.inst b.inst do
    let one (cs : Array Name) (c : Name) := if cs.contains c then cs else cs.push c
    let mut cs := #[]
    -- the trees of the classes that are not one object: the same entries in the same order (which decides the first one tried)?
    for (k, _) in differ (fun x y => ptrEq x y) a.inst.discrTree.root b.inst.discrTree.root do
      let vals (d : Instances) := match d.discrTree.root.find? k with | some t => trieVals t #[] | none => #[]
      let x := vals a.inst; let y := vals b.inst
      unless x.size == y.size && (x.zip y).all fun (x, y) => ptrEq x y do cs := one cs (match k with | .const c _ => c | _ => every)
    for (n, _) in differ (fun _ _ => true) a.inst.erased.set b.inst.erased.set do
      let e? := match a.inst.instanceNames.find? n with | some e => some e | none => b.inst.instanceNames.find? n
      cs := one cs (match (e?.bind (·.keys[0]?) : Option DiscrTree.Key) with | some (.const c _) => c | _ => every)
    unless cs.isEmpty do d := { d with inst := true, classes := cs }
  let st (x y : SMap Name ReducibilityStatus) := if ptrEq x.map₁ y.map₁ then some ((differ (· == ·) x.map₂ y.map₂).map (·.1)) else none
  let some rs := st a.red b.red | return { all := true }
  let half (a b : NameMap ReducibilityStatus) := a.foldl (fun o n s => if b.find? n == some s then o else o.push n) (#[] : Array Name)
  let cs := if ptrEq a.redc b.redc then #[] else half a.redc b.redc ++ half b.redc a.redc
  let mp (x y : SMap Name (Array Nat)) := if ptrEq x.map₁ y.map₁ then some ((differ (· == ·) x.map₂ y.map₂).map (·.1)) else none
  let some k1 := mp a.cls.outParamMap b.cls.outParamMap | return { all := true }
  let some k2 := mp a.cls.outLevelParamMap b.cls.outLevelParamMap | return { all := true }
  return { d with names := rs ++ cs ++ k1 ++ k2 }
@[implemented_by diffImpl] opaque World.diff (a b : World) : Diff

unsafe def sameConstImpl (a b : Environment) (n : Name) : Bool := match a.asyncConsts.find? n, b.asyncConsts.find? n with
  | some x, some y => ptrEq x y
  | _, _ => false
@[implemented_by sameConstImpl] opaque sameConst (a b : Environment) (n : Name) : Bool

/-- was there -/
def there (env : Environment) (n : Name) : Bool := (env.getModuleIdxFor? n).isSome || env.containsOnBranch n

/-- Lean looks for one constant by a made-up name (`f._sunfold` when it unfolds `f`): is there one in only one of the two environments whose `f` is in both? Walks what was added since the two parted. -/
unsafe def sunImpl (a b : Environment) : Bool := go a.asyncConsts.revList a.asyncConsts.size b.asyncConsts.revList b.asyncConsts.size
where
  odd (o : Environment) (c : AsyncConst) : Bool := match c.constInfo.name with | .str p s => s == Meta.smartUnfoldingSuffix && there o p | _ => false
  go (x : List AsyncConst) (n : Nat) (y : List AsyncConst) (m : Nat) : Bool := if ptrEq x y then false else match x, y with
    | c :: x', d :: y' => if n > m then odd b c || go x' (n - 1) y m else if m > n then odd a d || go x n y' (m - 1) else odd b c || odd a d || go x' (n - 1) y' (m - 1)
    | c :: x', [] => odd b c || go x' (n - 1) [] m
    | [], d :: y' => odd a d || go [] n y' (m - 1)
    | [], [] => false
@[implemented_by sunImpl] opaque sunLater (a b : Environment) : Bool

/-- the answer `v` from another world still holds: no instance of a class it asked differs, and no constant it can have met is spoken of otherwise.
A constant made after the search cannot be in the question (it is the same question), nor behind it; only a new instance or hint could bring it in. -/
def fits (d : Diff) (v : Val) (env : Environment) : Bool :=
  !d.all && !(d.inst && v.asked.contains every) && !d.classes.any (fun c => c == every || v.asked.contains c) && !d.names.any fun n => there v.env n && there env n

def world (env : Environment) (opts : Options) : World :=
  { inst := instanceExtension.getState env, red := reducibilityExtraExt.getState env, redc := reducibilityCoreExt.getState (asyncMode := .local) env
    cls := classExtension.getState (asyncMode := .local) env, hint := unificationHintExtension.getState env, opts }

/-- what is still to be visited: locals, metavariables, universe metavariables -/
structure Roots where
  fv : CollectFVars.State := {}
  mv : CollectMVars.State := {}
  lv : CollectLevelMVars.State := {}

def Roots.add (r : Roots) (e : Expr) : Roots :=
  { fv := if e.hasFVar then collectFVars r.fv e else r.fv, mv := if e.hasExprMVar then e.collectMVars r.mv else r.mv, lv := if e.hasLevelMVar then collectLevelMVars r.lv e else r.lv }

structure Reached where
  ab : Array (FVarId × Expr × Option Expr) := #[]   -- in the order of the context
  ms : Array (MVarId × Expr) := #[]   -- its kind and type as one term
  us : Array (LMVarId × Expr) := #[]

/-- all that the roots can reach and that is not known yet; none: something the key cannot say (an open place of another context, a delayed assignment) -/
partial def reach (have_ : FVarIdSet) (ms0 : Array MVarId) (us0 : Array LMVarId) (localInsts : LocalInstances) (roots : Roots) : MetaM (Option Reached) := do
  let lctx ← getLCtx
  let mut s := roots
  let mut r := #[]
  let mut ms := #[]
  let mut i := 0
  let mut j := 0
  while i < s.fv.fvarIds.size || j < s.mv.result.size do
    if h : i < s.fv.fvarIds.size then
      let x := s.fv.fvarIds[i]
      i := i + 1
      if have_.contains x then continue
      let some d := lctx.find? x | continue   -- `__wild__`
      let t ← instantiateMVars d.type
      let v ← d.value?.mapM instantiateMVars
      s := s.add t
      if let some v := v then s := s.add v
      r := r.push (d.index, x, t, v)
    else if h : j < s.mv.result.size then
      let m := s.mv.result[j]
      j := j + 1
      if ms0.contains m then continue
      let d ← m.getDecl
      if (← m.isDelayedAssigned) || (!d.kind.isSyntheticOpaque && d.localInstances != localInsts) then return none
      let t ← instantiateMVars d.type
      s := s.add t
      ms := ms.push (m, mkApp (mkRawNatLit (match d.kind with | .natural => 0 | .synthetic => 1 | .syntheticOpaque => 2)) t)
  -- universes in the order of their names, and after how many of those known before: Lean sorts `max u v` by these names (`Level.normLt`), so with another order the answer is written otherwise
  let us ← ((s.lv.result.filter (!us0.contains ·)).qsort fun u v => u.name.lt v.name).mapM fun u => do
    return (u, mkRawNatLit ((if ← isLevelMVarAssignable u then 4 else 3) + 2 * us0.countP (·.name.lt u.name)))
  if !(ms.isEmpty && us.isEmpty) && !(← openQ.get) then return none
  return some { ab := (r.qsort (·.1 < ·.1)).map (·.2), ms, us }

/-- kinds and names of the binders of a type; 7: none. `==` of terms sees neither; an answer brings the names of its question into the file. `names := false`: the kinds only -/
def kinds (e : Expr) (names := true) : UInt64 :=
  let name (n : Name) : UInt64 := if names then n.hash else 0
  match e with
  | .forallE n d b i => mixHash (mixHash (name n) (mixHash (kinds d names) (if i.isInstImplicit then 11 else 13))) (kinds b names)
  | .mdata _ e => kinds e names
  | .letE n t v b _ => mixHash (mixHash (name n) (mixHash (kinds t names) (kinds v names))) (kinds b names)
  | .lam n d b i => mixHash (mixHash (name n) (mixHash (kinds d names) (if i.isInstImplicit then 17 else 19))) (kinds b names)
  | .app f a => let x := kinds f names; let y := kinds a names; if x == 7 && y == 7 then 7 else mixHash x y
  | _ => 7
def kindsOf (es : Array Expr) : UInt64 := es.foldl (fun h e => mixHash h (kinds e)) 7

structure Closed where
  key : Key
  xs : Array Expr
  have_ : FVarIdSet
  ms : Array MVarId
  us : Array LMVarId

partial def renLevel (f : LMVarId → Option Level) (u : Level) : Level := u.replace fun | .mvar m => f m | u => if u.hasMVar then none else some u
def renExpr (f : MVarId → Option Expr) (g : LMVarId → Option Level) (e : Expr) : Expr := if !e.hasMVar then e else e.replace fun e =>
  if !e.hasMVar then some e else match e with
  | .mvar m => f m
  | .sort u => some (.sort (renLevel g u))
  | .const n us => some (.const n (us.map (renLevel g)))
  | _ => none
/-- open places become numbers -/
def number (ms : Array MVarId) (us : Array LMVarId) : Expr → Expr :=
  renExpr (fun m => (ms.idxOf? m).map fun i => .mvar ⟨.num `_memo i⟩) (fun u => (us.idxOf? u).map fun i => .mvar ⟨.num `_memo i⟩)
/-- and the numbers those of today -/
def unnumber (ms : Array MVarId) (us : Array LMVarId) : Expr → Expr :=
  renExpr (fun | ⟨.num `_memo i⟩ => ms[i]?.map .mvar | _ => none) (fun | ⟨.num `_memo i⟩ => us[i]?.map .mvar | _ => none)

def closeLocals (num : Expr → Expr) (xs : Array Expr) (from_ : Nat) (ab : Array (FVarId × Expr × Option Expr)) : Array Expr := Id.run do
  let mut ls := Array.mkEmpty ab.size
  for h : i in [0:ab.size] do
    let (_, t, v) := ab[i]
    let t := num (t.abstractRange (from_ + i) xs)
    ls := ls.push <| match v with | none => t | some v => .letE `v t (num (v.abstractRange (from_ + i) xs)) (.bvar 0) false
  return ls

def close (type : Expr) (depth : Nat) (cfg : UInt64) (exporting : Bool) (localInsts : LocalInstances) : MetaM (Option Closed) := do
  if type.hasMVar && !(← openQ.get) then return none
  let some r ← reach {} #[] #[] localInsts (({} : Roots).add type) | return none
  let xs := r.ab.map (mkFVar ·.1)
  let ms := r.ms.map (·.1); let us := r.us.map (·.1)
  let ls := closeLocals (number ms us) xs 0 r.ab
  let holes := r.ms.map (fun x => number ms us (x.2.abstract xs)) ++ r.us.map (·.2)
  let type := number ms us (type.abstract xs)
  let h := ls.foldl (fun h e => mixHash h e.hash) (mixHash type.hash (mixHash cfg (mixHash (hash depth) (hash exporting))))
  let h := holes.foldl (fun h e => mixHash h e.hash) h
  let bi := mixHash (kinds type) (mixHash (kindsOf ls) (kindsOf holes))
  let h := mixHash h bi
  return some { key := { hash := h, bi, locals := ls, type, holes, depth, cfg, exporting }, xs, ms, us, have_ := r.ab.foldl (fun s x => s.insert x.1) {} }

/-- the local instances a search that asked `asked` can have used, closed on top of the question; and all variables -/
def nearOf (c : Closed) (localInsts : LocalInstances) (asked : Array Name) : MetaM (Option (Near × Closed)) := do
  let is := if asked.contains every then localInsts else localInsts.filter fun i => asked.contains i.className
  if is.isEmpty then return some ({}, c)
  let some r ← reach c.have_ c.ms c.us localInsts (is.foldl (fun s i => s.add i.fvar) {}) | return none
  let xs := c.xs ++ r.ab.map (mkFVar ·.1)
  let ms := c.ms ++ r.ms.map (·.1); let us := c.us ++ r.us.map (·.1)
  let locals := closeLocals (number ms us) xs c.xs.size r.ab
  let holes := r.ms.map (fun x => number ms us (x.2.abstract xs)) ++ r.us.map (·.2)
  let near := { locals, holes, bi := mixHash (kindsOf locals) (kindsOf holes), insts := is.map fun i => (i.className, (xs.idxOf? i.fvar).getD xs.size) }
  return some (near, { c with xs, ms, us })

/-- the number of the world of this moment, what is remembered for the question, and what differs from the worlds of those answers -/
def look (mod : Name) (w : World) (k : Key) : BaseIO (Nat × Array (Val × Diff)) := files.atomically do
  let m ← modifyGet fun m => (m, {})
  let mut f := m.getD mod {}
  let m := m.erase mod
  let mut i := 0
  if let some j := ((List.range f.worlds.size).reverse).find? (fun j => f.worlds[j]!.same w) then i := j else
    i := f.worlds.size
    if let some h ← log.get then
      let d := (f.worlds.back?.map (·.diff w)).getD {}
      let o := (f.worlds.back?.map fun b => (optsOf b.opts).map (·.1) ++ (optsOf w.opts).map (·.1)).getD []
      discard (h.putStr s!"W\t{mod}\t{if d.all then "all " ++ toString o else if d.classes.isEmpty then "names" else "instances"}\t{d.classes}\t{d.names}\n").toBaseIO
    f := { f with worlds := f.worlds.push w }
  let mut r := #[]
  for v in f.tab.getD k #[] do
    if v.world == i then r := r.push (v, {}) else
      let d ← match f.diffs[(v.world, i)]? with
        | some d => pure d
        | none => do let d := f.worlds[v.world]!.diff w; f := { f with diffs := f.diffs.insert (v.world, i) d }; pure d
      r := r.push (v, d)
  set (m.insert mod f)
  return (i, r)

/-- at most 12 answers for one question, the oldest go -/
def store (mod : Name) (k : Key) (v : Val) : BaseIO Unit := files.atomically do
  modify fun m => match m[mod]? with
    | none => m
    | some f =>
      let a := f.tab.getD k #[]
      let a := (if a.size < 12 then a else a.eraseIdx! 0).push { v with id := f.n }
      (m.erase mod).insert mod { f with n := f.n + 1, tab := f.tab.insert k a }

def dropM (mod : Name) : BaseIO File := files.atomically do modifyGet fun m => (m.getD mod {}, m.erase mod)
def onFile (mod : Name) (g : File → File) : BaseIO Unit := files.atomically do modify fun m => match m[mod]? with | none => m | some f => (m.erase mod).insert mod (g f)

/-- one more hit of this file; how many it had -/
def hit (mod : Name) : BaseIO Nat := files.atomically do modifyGet fun m => match m[mod]? with | none => (0, m) | some f => (f.hits, (m.erase mod).insert mod { f with hits := f.hits + 1 })

/-- the constants of this file in the question -/
def ownOf (env : Environment) (k : Key) (near : Near) : Array Name :=
  let f (o : Array Name) (e : Expr) := e.foldConsts o fun n o => if (env.getModuleIdxFor? n).isSome || o.contains n then o else o.push n
  near.holes.foldl f (near.locals.foldl f (k.holes.foldl f (k.locals.foldl f (f #[] k.type))))

/-- does `x` and puts back all it did to the state of the file: the counter of names, the environment, the caches, the open places. The caches must go back WITH the counter: they can speak of a name that is given a second time. -/
def noTrace (x : MetaM α) : MetaM α := do
  let c ← getThe Core.State; let s ← get
  let r ← x
  set s; set c
  return r

def roomNow : MetaM Nat := return (← readThe Core.Context).maxRecDepth - (← readThe Core.Context).currRecDepth

/-- why an answer is not used: the furthest check it passed -/
inductive Why where | first | room | time | own | options | inst | names | near
  deriving Repr, BEq
def Why.rank (w : Why) : Nat := match w with | .first => 0 | .own => 1 | .options => 2 | .inst => 3 | .names => 4 | .near => 5 | .time => 6 | .room => 7

/-- the first answer that holds here, with the variables of today; `strict := false` leaves out time and depth (for what Lean's own cache answers) -/
def findWhy (c : Closed) (localInsts : LocalInstances) (vs : Array (Val × Diff)) (wi : Nat) (env : Environment) (strict := true) : MetaM (Except Why (Val × Closed)) := do
  let max := synthInstance.maxHeartbeats.get (← getOptions) * 1000
  let room ← roomNow
  let mut why := Why.first
  let far (a b : Why) := if a.rank < b.rank then b else a
  for (v, d) in vs.reverse do
    unless v.own.all (sameConst v.env env) do why := far why .own; continue
    unless v.world == wi || fits d v env do why := far why (if d.all then .options else if d.names.any fun n => there v.env n && there env n then .names else .inst); continue
    let some (n, c') ← nearOf c localInsts v.asked | continue
    unless n == v.near do why := far why .near; continue
    if strict && !(max == 0 || v.cost < max) then why := far why .time; continue
    if strict && !(v.room ≤ room) then why := far why .room; continue
    if sunLater v.env env then why := far why .own; continue
    return .ok (v, c')
  return .error why
def find (c : Closed) (localInsts : LocalInstances) (vs : Array (Val × Diff)) (wi : Nat) (env : Environment) (strict := true) : MetaM (Option (Val × Closed)) :=
  return (← findWhy c localInsts vs wi env strict).toOption

/-- makes the search and gives the classes it asked; an outer search has asked them too -/
def recorded (search : MetaM α) : MetaM (Except Exception α × Array Name) := do
  let old ← swapAsked (some #[])
  let r ← tryCatchRuntimeEx (return .ok (← search)) fun e => return .error e
  let a := (← swapAsked old).getD #[every]
  let a := match r with | .error (.error ..) => if a.contains stopped then a else a.push stopped | _ => a
  addAsked a
  return (r, a)

initialize low : IO.Ref Nat ← IO.mkRef 128   -- MEMO_LOW: the little room; 0: the rule of p2
/-- an answer of Lean's own cache inside a search cost that search nothing; the next declaration, whose cache is empty, pays for it. So the search notes the cost of such an answer as well, once per answer, among the classes it asked. -/
def costName (id cost : Nat) : Name := .num (.num `_cost id) cost
def split (asked : Array Name) : Nat × Array Name := asked.foldl (init := (0, #[])) fun (n, a) x => match x with | .num (.num `_cost _) c => (n + c, a) | _ => (n, a.push x)

def isStuck : Exception → Bool | .internal id _ => id == isDefEqStuckExceptionId | _ => false

/-- counting only (MEMO_SUB=1): the sub-goals of the running outermost search with the time they began; what earlier searches of the file have shown of a sub-goal (1 seen, 2 has no answer, 4 answered); of each instance: tries, successes, ns -/
structure Subs where
  now : Std.HashMap UInt32 (Array (UInt64 × UInt64)) := {}
  known : Std.HashMap UInt64 Nat := {}
  fresh : Std.HashMap UInt32 (Array (UInt64 × Nat)) := {}
  inst : Std.HashMap Name (Nat × Nat × UInt64) := {}
  tries : Std.HashMap UInt32 (Nat × Nat × UInt64 × UInt64) := {}
  deriving Inhabited
initialize subs : IO.Ref Subs ← IO.mkRef {}
def subHash (key : Expr) : MetaM UInt64 := do
  let li ← getLocalInstances
  let some c ← close key 0 0 false li | return 0
  return li.foldl (fun h i => mixHash h (hash i.className)) c.key.hash
def subNote (key : Expr) : MetaM Unit := do
  let h ← subHash key
  let t ← cpu; let i ← tid
  subs.modify (fun s => { s with now := s.now.insert i ((s.now.getD i #[]).push (h, t)) })
def subReset : BaseIO Unit := do
  let i ← tid
  subs.modify (fun s => { s with now := s.now.erase i, fresh := s.fresh.erase i, tries := s.tries.erase i })
/-- time by sub-goal: from its beginning to that of the next -/
def subEnd (_mod : Name) (t2 : UInt64) : BaseIO String := do
  unless ← subQ.get do return ""
  let i ← tid
  subs.modifyGet fun s => Id.run do
    let a := s.now.getD i #[]
    let mut all := 0; let mut seen := 0; let mut no := 0; let mut yes := 0; let mut n := 0; let mut root := 0
    for h : k in [0:a.size] do
      let (h, t) := a[k]
      let d := ((a[k+1]?.map (·.2)).getD t2) - t
      let b := s.known.getD h 0
      all := all + d
      if k == 0 then root := d
      if k > 0 && b != 0 then seen := seen + d; n := n + 1
      if k > 0 && b &&& 2 != 0 then no := no + d
      if k > 0 && b &&& 4 != 0 then yes := yes + d
    let known := a.foldl (fun m (h, _) => m.insert h (m.getD h 0 ||| 1)) s.known
    let known := (s.fresh.getD i #[]).foldl (fun m (h, b) => m.insert h (m.getD h 0 ||| b)) known
    let (f, g, tf, tg) := s.tries.getD i (0, 0, 0, 0)
    return (s!"\t{a.size}\t{n}\t{all / 1000}\t{root / 1000}\t{seen / 1000}\t{no / 1000}\t{yes / 1000}\t{f}\t{g}\t{tf / 1000}\t{tg / 1000}", { s with known })
def subDrop (mod : Name) : BaseIO Unit := do
  unless ← subQ.get do return
  let s ← subs.swap {}
  if let some h ← log.get then for (n, a, b, t) in s.inst do discard (h.putStr s!"I\t{mod}\t{n}\t{a}\t{b}\t{t / 1000}\n").toBaseIO

open SynthInstance in
/-- Lean's `generate`, `step`, `synth`, `main` (4.34.1, Apache 2.0), with a clock at `tryResolve`; for counting -/
def generateT : SynthM Unit := do
  let gNode ← getTop
  if gNode.currInstanceIdx == 0  then
    modify fun s => { s with generatorStack := s.generatorStack.pop }
  else
    let key  := gNode.key
    let idx  := gNode.currInstanceIdx - 1
    let inst := gNode.instances[idx]!
    let mctx := gNode.mctx
    let mvar := gNode.mvar
    if backward.synthInstance.canonInstances.get (← getOptions) then
      unless gNode.typeHasMVars do
        if let some entry := (← get).tableEntries[key]? then
          if entry.answers.any fun answer => answer.result.numMVars == 0 then
            modify fun s => { s with generatorStack := s.generatorStack.pop }
            return
    discard do withMCtx mctx do
      modifyTop fun gNode => { gNode with currInstanceIdx := idx }
      let t0 ← cpu
      let r ← tryResolve mvar inst
      let d := (← cpu) - t0
      let i ← tid
      let n := inst.val.getAppFn.constName?.getD `_local
      subs.modify (fun s =>
        let (a, b, t) := s.inst.getD n (0, 0, 0)
        let (f, g, tf, tg) := s.tries.getD i (0, 0, 0, 0)
        { s with inst := s.inst.insert n (a + 1, if r.isSome then b + 1 else b, t + d), tries := s.tries.insert i (if r.isSome then (f, g + 1, tf, tg + d) else (f + 1, g, tf + d, tg)) })
      if let some (mctx, subgoals) := r then
        consume { key, mvar, subgoals, mctx, size := 0 }
        return some ()
      return none
open SynthInstance in
partial def synthT : SynthM (Option AbstractMVarsResult) := do
  checkSystem
  let s ← get
  if !s.resumeStack.isEmpty then resume
  else if !s.generatorStack.isEmpty then generateT
  else return none
  match ← getResult with
  | none => synthT
  | some r => return r
open SynthInstance in
def mainT (type : Expr) (maxResultSize : Nat) : MetaM (Option AbstractMVarsResult) := do
  unless ← subQ.get do return ← SynthInstance.main type maxResultSize
  withCurrHeartbeats do
    let mvar ← mkFreshExprMVar type
    let key  ← mkTableKey type
    let action : SynthM (Option AbstractMVarsResult) := do
      newSubgoal (← getMCtx) key mvar Waiter.root
      synthT
    let (r, s) ← tryCatchRuntimeEx (action.run { maxResultSize, maxHeartbeats := getMaxHeartbeats (← getOptions) } |>.run {})
      fun ex => if ex.isRuntime then throwError "failed to synthesize{indentExpr type}\n{ex.toMessageData}{useDiagnosticMsg}" else throw ex
    let i ← tid
    for (k, e) in s.tableEntries do
      if !e.answers.isEmpty || r.isNone then
        let h ← subHash k
        subs.modify (fun s => { s with fresh := s.fresh.insert i ((s.fresh.getD i #[]).push (h, if e.answers.isEmpty then 2 else 4)) })
    return r

set_option compiler.ignoreBorrowAnnotation true in
/-- called by memo.c before `mkGeneratorNode? key mvar`, which asks for the instances of one class -/
@[export memo_note] def note (key : Expr) : MetaM Unit := do
  let hb ← IO.getNumHeartbeats
  let c ← match key.getForallBody.getAppFn with
    | .const c _ => if isClass (← getEnv) c then pure c else more
    | _ => more
  addAsked #[c]
  if ← subQ.get then subNote key
  IO.setNumHeartbeats hb
where more : MetaM Name := return ((← noTrace (observing? (forallTelescopeReducing key fun _ t => isClass? t))).join).getD every

def toStore (c : Closed) (a : Option AbstractMVarsResult) : Option (Option AbstractMVarsResult) := match a with
  | none => some none
  | some a =>
    let e := number c.ms c.us (a.expr.abstract c.xs)
    let foreign (e : Expr) : Bool := (e.collectMVars {}).result.any (fun m => m.name.getPrefix != `_memo) || (collectLevelMVars {} e).result.any (fun m => m.name.getPrefix != `_memo)
    if e.hasFVar || e.hasMVar && foreign e then none else some (some { a with expr := e })
def ofStore (c : Closed) (a : AbstractMVarsResult) : AbstractMVarsResult := { a with expr := (unnumber c.ms c.us a.expr).instantiateRev c.xs }

/-- the type as it is printed, about: variables by their names -/
def text (e : Expr) : MetaM UInt64 := do
  let lctx ← getLCtx
  return (e.replace fun | .fvar x => (lctx.find? x).map fun d => .const (d.userName.eraseMacroScopes) [] | .mvar _ => some (.const `_m []) | .sort _ => some (.sort .zero) | .const n (_ :: _) => some (.const n []) | _ => none).hash

abbrev Search := MetaM (Option AbstractMVarsResult)

/-- the search with little room first; a stop there (any error but `stuck`) says nothing: again with all the room there is. Gives the room it was made with. -/
def shallow (search : MetaM α) : MetaM ((Except Exception α × Array Name) × Nat) := do
  let room ← roomNow
  let l ← low.get
  if l == 0 || room ≤ l then return (← recorded search, room)
  let hb ← IO.getNumHeartbeats
  let g ← getNGen; let s ← get
  let r ← withTheReader Core.Context (fun c => { c with currRecDepth := c.maxRecDepth - l }) (recorded search)
  let bad := match r.1 with | .error e => !isStuck e | _ => false
  if bad || r.2.contains stopped then IO.setNumHeartbeats hb; set s; setNGen g; return (← recorded search, room)
  return (r, l)

def valOf (room : Nat) (c : Closed) (localInsts : LocalInstances) (r : Except Exception (Option AbstractMVarsResult)) (asked : Array Name) (cost names wi : Nat) (env : Environment) : MetaM (Option Val) := do
  let (stuck, r) ← match r with | .ok r => pure (false, r) | .error e => if isStuck e then pure (true, none) else return none
  let (more, asked) := split asked
  let cost := cost + more
  if asked.contains stopped then return none
  let some (near, c') ← nearOf c localInsts asked | return none
  let some ans := toStore c' r | return none
  return some { stuck, ans, cost, names, room, asked, near, world := wi, env, own := ownOf env c.key near, id := 0 }

/-- does the remembered answer give the one who asks what the search `r` made here gives? Both in the variables of today (`c'`: those of the remembered answer).
The stored forms must not be compared: they count the locals from the last one, and which locals are counted hangs on the classes the search asked (`nearOf`), so one instance can be written with other numbers, and two with the same.
Names of binders may differ: Lean's own cache of instances takes `(j : G) → C` and `G → C` for one question and answers the second with the names of the first, so they hang on what was asked before, also without this memory (`names := true` asks for them, too). -/
def agree (c' : Closed) (o : Val) (r : Except Exception (Option AbstractMVarsResult)) (names := false) : Bool := match r with
  | .error e => o.stuck && isStuck e
  | .ok none => !o.stuck && o.ans.isNone
  | .ok (some b) => !o.stuck && match o.ans.map (ofStore c') with
    | some a => a.expr == b.expr && kinds a.expr names == kinds b.expr names && a.paramNames.size == b.paramNames.size && a.mvars.size == b.mvars.size
    | none => false

def ofExcept' (r : Except Exception α) : MetaM α := match r with | .ok a => pure a | .error e => throw e

/-- MEMO=2: every search is made; the line says what the memory would have answered and why Lean's own did not -/
def counted (localInsts : LocalInstances) (type keyType : Expr) (search : Search) : Search := do
  let hb ← IO.getNumHeartbeats
  let t0 ← cpu
  let env ← getEnv
  let cfg := (← read).keyedConfig.key
  let depth := (← read).synthPendingDepth
  let c? ← close keyType depth cfg env.isExporting localInsts
  let mod := env.mainModule
  let w := world env (← getOptions)
  let (wi, vs) ← match c? with | some c => look mod w c.key | none => look mod w { hash := 0, locals := #[], type := .bvar 0, depth := 0, cfg := 0, exporting := false }
  let old! ← match c? with | some c => findWhy c localInsts vs wi env | none => pure (.error .first)
  let old? := old!.toOption
  let why := match old! with | .ok _ => "hit" | .error w => (toString (repr w)).replace "Memo.Why." ""
  let t1 ← cpu
  let outer ← enter 1
  IO.setNumHeartbeats hb
  let h0 ← IO.getNumHeartbeats
  let g0 := (← getNGen).idx
  if outer == 0 then subReset
  let ((r, asked), room) ← shallow search
  let e ← IO.getNumHeartbeats
  let t2 ← cpu
  discard (enter (0 - 1))
  let sub ← if outer == 0 then subEnd mod t2 else pure ""
  let mut res := match r with | .ok (some _) => "+" | .ok none => "-" | .error e => if isStuck e then "s" else "x"
  if let some c := c? then
    match old?, ← valOf room c localInsts r asked (e - h0) ((← getNGen).idx - g0) wi env with
    | some (o, c'), some v =>
      unless agree c' o r do res := res ++ "D"; IO.eprintln s!"memo: DIFFERENT {type}\n was {o.ans.map (·.expr)}\n now {v.ans.map (·.expr)}"
      unless o.asked.contains every || v.asked.contains every || o.asked.all v.asked.contains && v.asked.all o.asked.contains do res := res ++ "A"
      if v.asked.contains every then res := res ++ "e"
      if v.cost != o.cost then res := res ++ "h"
      if v.names != o.names then res := res ++ "n"
      if o.world != wi then res := res ++ "w"
    | none, some v => if v.asked.contains every then res := res ++ "e"
                      if v.own.any (·.isInternalDetail) then res := res ++ "p"
                      store mod c.key v
    | _, none => res := res ++ "o"
  line t0 t1 t2 outer c? old? wi vs.size res cfg depth (why ++ sub)
  IO.setNumHeartbeats e
  ofExcept' r
where
  line (t0 t1 t2 : UInt64) (outer : UInt32) (c? : Option Closed) (old? : Option (Val × Closed)) (wi cands : Nat) (res : String) (cfg : UInt64) (depth : Nat) (more : String) : MetaM Unit := do
    let some h ← log.get | return
    let ctx ← readThe Core.Context
    let pos := (ctx.ref.getPos?.map fun p => (ctx.fileMap.toPosition p).line).getD 0
    let q ← text (← instantiateMVars type)
    let cls := (type.getForallBody.getAppFn.constName?).getD .anonymous
    let ownh := match c? with | some c => c.key.hash | none => 0
    let insth := localInsts.foldl (fun (h : UInt64) i => mixHash h (hash i.className)) ownh
    let kh := if c?.isSome then insth else 0
    let mv := if keyType.hasExprMVar then "e" else if keyType.hasLevelMVar then "l" else if c?.isNone then "c" else "."
    let flags := s!"{if ctx.initHeartbeats == 0 then 0 else ctx.initHeartbeats}"
    h.putStr s!"{(← getEnv).mainModule}\t{pos}\t{← tid}\t{flags}\t{outer}\t{(t2 - t1) / 1000}\t{(t1 - t0) / 1000}\t{q}\t{ownh}\t{insth}\t{kh}\t{wi}\t{cfg}\t{depth}\t{mv}\t{if old?.isSome then "R" else "N"}\t{res}\t{cls}\t{(← read).zetaDeltaSet.isEmpty}\t{(← read).customCanUnfoldPredicate?.isSome}\t{cands}\t{more}\n"

initialize watchN : IO.Ref Nat ← IO.mkRef 0   -- MEMO_WATCH=N: every N-th remembered answer is searched again; 0: none

/-- is this hit searched again? The file alone decides, never what runs beside it: its own count of hits, begun at a number made of its name, so that of the files with few hits some are watched too -/
def chosen (n : Nat) (mod : Name) (hits : Nat) : Bool := (mod.hash.toNat + hits) % n == 0

/-- a search only to compare. It leaves nothing behind: not in the state (`noTrace`), not in what an outer search has asked, and not in the memory (`remembered` looks at the depth and neither counts nor stores):
what it finds on its way it finds with warmer caches and fewer fresh names, and a later hit would charge those. -/
def aside (x : MetaM α) : MetaM α := do
  let a ← swapAsked none; discard (enter 1)
  try noTrace x finally discard (enter (0 - 1)); discard (swapAsked a)

/-- none: the answer `o` is what a search gives here, asking for no other class; a search that is stopped says nothing -/
def watch (c c' : Closed) (localInsts : LocalInstances) (type : Expr) (o : Val) (wi : Nat) (env : Environment) (search : Search) : MetaM (Option (Except Exception (Option AbstractMVarsResult))) := do
  let n ← watchN.get
  if n == 0 || (← enter 0) != 0 then return none
  let k ← hit env.mainModule
  unless chosen n env.mainModule k do return none
  let t0 ← cpu
  let ((r, asked), room) ← aside (shallow search)
  let t1 ← cpu
  let some v ← valOf room c localInsts r asked 0 0 wi env | return none
  let same := agree c' o r
  let less := !(o.asked.contains every || v.asked.contains every) && !v.asked.all o.asked.contains
  onFile env.mainModule fun f => let (a, b, t) := f.watched; { f with watched := (a + 1, if same && !less then b else b + 1, t + (t1 - t0)), named := if same && !agree c' o r (names := true) then f.named + 1 else f.named }
  if same && !less then return none
  IO.eprintln s!"memo: WATCH {if same then "NOTES" else "ANSWER"} DIFFERENT in {env.mainModule}: {type}\n was {o.ans.map (·.expr)} asked {o.asked}\n now {v.ans.map (·.expr)} asked {v.asked}"
  addAsked asked
  return some r

/-- MEMO=1 -/
def remembered (localInsts : LocalInstances) (keyType : Expr) (search : Search) : Search := do
  if keyType.hasMVar && !(← openQ.get) || (← read).customCanUnfoldPredicate?.isSome || !(← read).zetaDeltaSet.isEmpty || (← read).trackZetaDelta then return ← search
  let hb ← IO.getNumHeartbeats
  let env ← getEnv
  let some c ← close keyType (← read).synthPendingDepth (← read).keyedConfig.key env.isExporting localInsts | do IO.setNumHeartbeats hb; search
  let mod := env.mainModule
  let (wi, vs) ← look mod (world env (← getOptions)) c.key
  if let some (o, c') ← find c localInsts vs wi env then
    addAsked o.asked
    let w ← watch c c' localInsts keyType o wi env search
    IO.setNumHeartbeats (hb + o.cost)
    let g ← getNGen; setNGen { g with idx := g.idx + o.names }
    if let some r := w then return ← ofExcept' r
    if o.stuck then Meta.throwIsDefEqStuck
    let r := o.ans.map (ofStore c')
    return r
  IO.setNumHeartbeats hb
  let g := (← getNGen).idx
  let ((r, asked), room) ← shallow search
  let e ← IO.getNumHeartbeats
  if (← enter 0) == 0 then if let some v ← valOf room c localInsts r asked (e - hb) ((← getNGen).idx - g) wi env then store mod c.key v
  IO.setNumHeartbeats e
  ofExcept' r

/-- Lean's own cache answers inside a running search: that search has asked, too, what the answer was found with; not known any more: every class -/
def fromLean (localInsts : LocalInstances) (keyType : Expr) : MetaM Unit := do
  let some a ← swapAsked none | return
  discard (swapAsked (some a))
  let hb ← IO.getNumHeartbeats
  let env ← getEnv
  let c? ← close keyType (← read).synthPendingDepth (← read).keyedConfig.key env.isExporting localInsts
  let o? ← match c? with
    | some c => do let (wi, vs) ← look env.mainModule (world env (← getOptions)) c.key; find c localInsts vs wi env (strict := false)
    | none => pure none
  addAsked (match o? with | some (o, _) => o.asked.push (costName o.id o.cost) | none => #[every])
  IO.setNumHeartbeats hb

/-- `Lean.Meta.synthInstanceCore?` of Lean 4.34.1 word for word (Apache 2.0, Leonardo de Moura and others), only the search itself goes through the memory -/
@[export memo_synth] unsafe def synth (type : Expr) (maxResultSize? : Option Nat) (c : Meta.Context) (s : IO.Ref Meta.State) (cc : Core.Context) (cs : IO.Ref Core.State) : EIO Exception (Option Expr) := go c s cc cs
where go : MetaM (Option Expr) := do
  let opts ← getOptions
  let maxResultSize := maxResultSize?.getD (synthInstance.maxSize.get opts)
  withTraceNode `Meta.synthInstance
    (fun _ => return m!"{← instantiateMVars type}") do
  withConfig (fun config => { config with isDefEqStuckEx := true, transparency := TransparencyMode.instances,
                                          foApprox := true, ctxApprox := true, constApprox := false, univApprox := false }) do
  withInTypeClassResolution do
    let localInsts ← getLocalInstances
    let type ← instantiateMVars type
    let { type, cacheKeyType, kind } ← preprocess type
    let cacheKey := { localInsts, type := cacheKeyType, synthPendingDepth := (← read).synthPendingDepth }
    match (← get).cache.synthInstance.find? cacheKey with
    | some abstResult? =>
      trace[Meta.synthInstance.cache] "cached: {type}"
      fromLean localInsts cacheKeyType
      let result? ← applyCachedAbstractResult? type abstResult?
      trace[Meta.synthInstance] "result {result?} (cached)"
      return result?
    | none =>
      trace[Meta.synthInstance.cache] "new: {type}"
      let search : Search := withNewMCtxDepth (allowLevelAssignments := true) do
        match kind with
        | .noMVars => mainT (← preprocessOutParam type) maxResultSize
        | .mvarsNoOutputParams => mainT type maxResultSize
        | .mvarsOutputParams => mainT (← preprocessOutParam type) maxResultSize
      let abstResult? ← if maxResultSize?.isSome || opts.hasTrace || (← read).trackZetaDelta then search else if (← mode.get) == 2 then counted localInsts type cacheKeyType search else remembered localInsts cacheKeyType search
      let result? ← applyAbstractResult? type abstResult?
      trace[Meta.synthInstance] "result {result?}"
      cacheResult cacheKey kind abstResult? result?
      return result?

public def install : IO Unit := do
  let m := ((← IO.getEnv "MEMO").bind String.toNat?).getD 0
  if m == 0 then return
  mode.set m
  openQ.set ((← IO.getEnv "MEMO_OPEN") != some "0")
  if let some l := (← IO.getEnv "MEMO_LOW").bind String.toNat? then low.set l
  if let some n := (← IO.getEnv "MEMO_WATCH").bind String.toNat? then watchN.set n
  subQ.set (m == 2 && (← IO.getEnv "MEMO_SUB") == some "1")
  if let some p ← IO.getEnv "MEMO_LOG" then log.set (some (← IO.FS.Handle.mk p .append))
  unless ← hook 0 do throw (.userError "memo: `synthInstanceCore?` begins otherwise: another Lean?")

public def dropFile (mod : Name) : BaseIO Unit := do 
  subDrop mod; let f ← dropM mod
  if (← watchN.get) != 0 then
    let (a, b, t) := f.watched
    discard (IO.eprintln s!"memo: watch {mod}: {f.hits} hits so far, {a} searched again, {b} different, {t / 1000} us").toBaseIO
    if f.named != 0 then discard (IO.eprintln s!"memo: names {mod}: {f.named} of these with other names of binders (Lean's own cache gives them, no alarm)").toBaseIO
end Memo
