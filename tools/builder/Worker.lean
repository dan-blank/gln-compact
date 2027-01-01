module
import all Lean.Environment
import all Lean.ScopedEnvExtension
import all Lean.Compiler.LCNF.Specialize
import all Lean.Meta.Match.MatcherInfo
import all Lean.Elab.Frontend
import all Lean.Language.Basic
import all Lean.LibrarySuggestions.SymbolFrequency
import all Lean.LibrarySuggestions.SineQuaNon
import Memo
public import Lean
open Lean Elab ScopedEnvExtension
/-! worker BASE [STACK in KB]: one process that keeps BASE (Mathlib) loaded and compiles many files in full, each with just the state its own imports give.
build.py starts it, chooses the order and hands over one line per file:
`text TAB module TAB options (k=v,...) TAB olean TAB ilean or nothing`; every file starts at once in a thread of its own; the end of the input ends the process.
Answer: `@@ TAB module TAB ok|alone TAB cpu seconds TAB own MB TAB ms for the state TAB messages as a JSON string`. `alone`: build.py compiles it the normal way
(`module` files, files without all of Mathlib, files above an `initialize`, every file with an error), so a failure always has the normal messages. -/

abbrev Table := Array (Array EnvExtensionEntry)   -- the entries of one extension, by module

structure LMod where
  name : Name
  data : ModuleData
  regions : Array CompactedRegion
  main : Array (Array EnvExtensionEntry)   -- by number of the extension
  ir : Array (Array EnvExtensionEntry)
  names : Array Name
  extra : Array Name

structure LBase where
  env : Environment
  have_ : NameSet
  root : Name
  idx : Std.HashMap Name Nat
  blank : Table   -- the table of every extension without any entry in BASE: one object for all
  none_ : Array EnvExtensionEntry   -- and its one empty row
  below : Array (Array Nat)   -- the imports of every module of BASE, by number
  scp : Std.HashMap Name (ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)

initialize cache : Std.Mutex (Std.HashMap Name LMod) ← Std.Mutex.new {}

def byIdx (b : LBase) (d : ModuleData) : Array (Array EnvExtensionEntry) := Id.run do
  let mut r := Array.replicate b.idx.size b.none_
  for (n, es) in d.entries do unless es.isEmpty do if let some i := b.idx[n]? then r := r.set! i es
  return r

def load (b : LBase) (n : Name) : IO LMod := do
  cache.atomically do   -- under the lock: a file mapped twice would be copied into own memory
  if let some m := (← get)[n]? then return m
  let ps ← readModuleDataPartsOfMod n
  let some (d, _) := ps.back? | throw (.userError s!"no data {n}")
  let ip ← if d.isModule then readIRPartsOfMod n else pure #[]
  let main := byIdx b d
  let ird := (ip.back?.map (·.1)).getD d
  let m : LMod := { name := n, data := d, regions := ps.map (·.2) ++ ip.map (·.2), main, ir := if d.isModule then byIdx b ird else main, names := d.constNames, extra := ird.extraConstNames }
  modify (·.insert n m); return m

partial def visit (b : LBase) (n : Name) : StateT (NameSet × Array LMod) IO Unit := do
  if b.have_.contains n || (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  let m ← load b n
  for i in m.data.imports do visit b i.module
  modify fun (s, a) => (s, a.push m)

/-- Would `lean` load the modules under this header in the order the state here has them: all of BASE, then `ms`? It goes the way `importModulesCore` goes, a module behind all its imports, and compares every step
with the numbers of BASE. The order decides which instance is tried first and which lemma `simp` takes, so a file that names a part of BASE first must not be compiled here. After the last module of BASE `visit` goes the same way. -/
partial def sameOrder (b : LBase) (ms : Array LMod) (imports : Array Import) : Bool :=
  let n0 := b.below.size
  let up : Std.HashMap Name LMod := ms.foldl (fun h m => h.insert m.name m) {}
  let rec inBase (k : Nat) : StateT (ByteArray × Nat) Option Unit := do
    if (← get).1.get! k != 0 then return
    modify fun (s, n) => (s.set! k 1, n)
    for j in b.below[k]! do inBase j
    guard ((← get).2 == k); modify fun (s, n) => (s, n + 1)
  let rec go (is : Array Import) : StateT (ByteArray × Nat) Option Unit := do
    for i in is do
      if (← get).2 == n0 then return   -- all of BASE is there, in its order
      match b.env.header.moduleName2Idx[i.module]? with
      | some k => inBase k.toNat
      | none => if let some m := up[i.module]? then go m.data.imports; guard ((← get).2 == n0)   -- a file of ours ends before all of BASE is there
  match (go imports).run (ByteArray.mk (Array.replicate n0 0), 0) with
  | some (_, _, n) => n == n0
  | none => false

unsafe def isSame (x y : Table) : Bool := ptrAddrUnsafe x == ptrAddrUnsafe y
unsafe def table (ext : Array (PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) (st : Array EnvExtensionState) (j : Nat) : Table := ((ext[j]!).toEnvExtension.getStateImpl st).importedEntries

/-- extensions whose state is a plain fold over all entries, with an empty list of own ones: they go on from the state they have (Kept.lean, `fold_goes_on`); Lean reads all of Mathlib's entries again.
Not `namespacesExt`: it exports what is in the second half of its map, so what comes from other files must not land there. -/
unsafe def goesOn (n : Name) (s : EnvExtensionState) (ms : Array (Array EnvExtensionEntry)) : Option EnvExtensionState :=
  let go {α σ : Type} (f : σ → α → σ) : EnvExtensionState := unsafeCast (([] : List α), ms.foldl (fun x es => (unsafeCast es : Array α).foldl f x) (unsafeCast s : List α × σ).2)
  if n == Lean.Compiler.LCNF.Specialize.specCacheExt.name then some (go Lean.Compiler.LCNF.Specialize.addEntry)
  else if n == Lean.Meta.Match.Extension.extension.name then some (go Lean.Meta.Match.Extension.State.addEntry)
  else none

/-- what `importModules` followed by the loading of the extensions gives, as a step on top of the state of BASE; none: BASE is not among the imports -/
unsafe def mkEnv (b : LBase) (mod : Name) (imports : Array Import) (opts : Options) : IO (Except String Environment) := do
  let (_, (_, ms)) ← (imports.forM fun i => visit b i.module).run ({}, #[])
  if !(imports.any (·.module == b.root) || ms.any fun m => m.data.imports.any (·.module == b.root)) then return .error "without all of Mathlib"
  if !sameOrder b ms imports then return .error s!"another order: `lean` loads the parts of {b.root} in another order for this file"
  if let some i := b.idx[regularInitAttr.ext.name]? then   -- `initialize`, `register_option`: a normal compile runs it for the files above; here it would act on all. (Those of Lean itself have run at the start, here and in `lean`.)
    if let some m := ms.find? (fun m => !(m.main[i]!).isEmpty && !([`Lean, `Init, `Std].contains m.name.getRoot)) then return .error s!"initialize in {m.name}"
  let k := b.env.base.private
  let n0 := k.header.modules.size
  let mut c2m := k.const2ModIdx
  let mut cs := k.constants.map₁
  let mut i := n0
  let mut n2i := k.header.moduleName2Idx
  for m in ms do
    for n in m.names, c in m.data.constants do
      match cs.getThenInsertIfNew? n c with
      | (p?, cs') =>
        cs := cs'
        if let some p := p? then
          if subsumesInfo cs c p then cs := cs.insert n c
          else if !subsumesInfo cs p c then throw (.userError s!"{n} is there twice")
      c2m := c2m.insertIfNew n i
    for n in m.extra do c2m := c2m.insertIfNew n i
    n2i := n2i.insert m.name i
    i := i + 1
  if c2m.size == k.const2ModIdx.size then   -- nothing above but BASE: a map of its own all the same, asked.c knows a file by the address of this map
    c2m := (c2m.insert `asked._own i).erase `asked._own
  let mods := ms.map fun m => ({ module := m.name, importAll := true, isExported := false, irPhases := .all, hasData := true } : EffectiveImport)
  let ext ← persistentEnvExtensionsRef.get
  let has := Id.run do   -- which extensions have an entry in the new modules
    let mut a := Array.replicate ext.size false
    for h : j in [0:ext.size] do if ms.any fun m => !(m.main[j]!).isEmpty || !(m.ir[j]!).isEmpty then a := a.set! j true
    return a
  let plain := !ms.any (·.data.isModule)   -- then the three tables get the same rows
  let blank := ms.foldl (fun a _ => a.push b.none_) b.blank
  -- A copied table costs its full length in fresh memory. So the empty ones are one object, and one that equals the main table stays one object with it (Kept.lean, `shared`).
  let app (st : Array EnvExtensionState) (get : LMod → Table) (like : Option (Array EnvExtensionState × Array EnvExtensionState)) : Array EnvExtensionState := Id.run do
    let mut st := st
    for h : j in [0:ext.size] do
      if ext[j].toEnvExtension.idx ≥ st.size then continue   -- the two side tables know only the extensions of Lean itself
      let old := table ext st j
      let new := if !has[j]! && isSame old b.blank then some blank else like.bind fun (m0, m1) => if plain && isSame old (table ext m0 j) then some (table ext m1 j) else none
      st := ext[j].toEnvExtension.modifyStateImpl st fun s => { s with importedEntries := match new with | some t => t | none => ms.foldl (fun a m => a.push ((get m)[j]!)) s.importedEntries }
    return st
  let main := app k.extensions (·.main) none
  let hd := { k.header with
    imports, modules := k.header.modules ++ mods, moduleName2Idx := n2i, importAllModules := k.header.importAllModules ++ mods
    moduleData := k.header.moduleData ++ ms.map (·.data), regions := k.header.regions ++ ms.flatMap (·.regions) }
  let priv : Kernel.Environment := { k with const2ModIdx := c2m, constants := { k.constants with map₁ := cs }, header := hd, extensions := main, irBaseExts := app k.irBaseExts (·.ir) (some (k.extensions, main)) }
  let mut env : Environment := { b.env with
    base.private := priv
    base.public := { b.env.base.public with const2ModIdx := c2m, header := { hd with regions := #[] } }
    checked := .pure priv
    serverBaseExts := app b.env.serverBaseExts (·.main) (some (k.extensions, main))
    importRealizationCtx? := none }
  -- asked.c opens the file's notes at a call of `setMainModule`: here, before the first question of the loop below. The environment itself stays as `lean` has it while it loads.
  if (env.setMainModule mod).mainModule != mod then return .error "no main module"
  for h : j in [0:ext.size] do
    unless ms.any (fun m => !(m.main[j]!).isEmpty) do continue
    let e := ext[j]
    let s := e.toEnvExtension.getState (asyncMode := .sync) env
    let new ← match b.scp[e.name]? with
      | some sc =>
        let st : StateStack EnvExtensionEntry EnvExtensionEntry EnvExtensionState := unsafeCast s.state
        let some x0 := st.stateStack.head? | throw (.userError "stack")
        let mut x := x0.state
        let mut se := st.scopedEntries
        for m in ms do
          for en in (unsafeCast (m.main[j]!) : Array (Entry EnvExtensionEntry)) do
            match en with
            | .global a => let v ← sc.descr.ofOLeanEntry x a { env, opts }; x := sc.descr.addEntry x v
            | .scoped ns a => let v ← sc.descr.ofOLeanEntry x a { env, opts }; se := se.insert ns v
        pure (unsafeCast ({ stateStack := [{ state := sc.descr.finalizeImport x }], scopedEntries := se } : StateStack EnvExtensionEntry EnvExtensionEntry EnvExtensionState))
      | none => match goesOn e.name s.state (ms.map (·.main[j]!)) with
        | some x => pure x
        | none => e.addImportedFn s.importedEntries { env, opts }
    env := e.toEnvExtension.setState (asyncMode := .sync) env { s with state := new }
  return .ok { env with importRealizationCtx? := some { env := unsafeCast env, opts, realizeMapRef := (← IO.mkRef {}) } }

/-! What a compile used and the finished terms do not show (INDEX=1 in the environment; off otherwise): lemmas `simp` used, also those proved by `rfl`, instances tried, definitions unfolded, notations and macros.
Lean counts the first three itself (`diagnostics`); its messages are taken out of the log here and written to `<ilean without .ilean>.used`. A file with an error goes the normal way, without this. -/
def plain : MessageData → MessageData
  | .withContext _ m | .withNamingContext _ m | .tagged _ m | .nest _ m | .group m => plain m
  | m => m

/-- the constant or text a part of such a message shows, with its full name -/
partial def words (ctx? : Option PPContext) : MessageData → BaseIO (Array (Name × String))
  | .withContext c m => words (some { env := c.env, mctx := c.mctx, lctx := c.lctx, opts := c.opts }) m
  | .withNamingContext _ m | .tagged _ m | .nest _ m | .group m => words ctx? m
  | .compose a b => return (← words ctx? a) ++ (← words ctx? b)
  | .ofFormatWithInfos f => do
    for (_, i) in f.infos do if let .ofTermInfo t := i then if let .const n _ := t.expr then return #[(n, toString n)]
    return #[(.anonymous, toString f.fmt)]
  | .ofLazy f _ => do match (← f ctx?).get? MessageData with | some m => words ctx? m | none => return #[]
  | _ => return #[]

def sections : List (String × String) := [("used theorems", "s"), ("tried theorems", "t"), ("used instances", "i"), ("unfolded declarations", "u"), ("unfolded instances", "u"), ("unfolded reducible declarations", "u"), ("Axioms", "x")]

def isCount (m : Message) : Bool := match plain m.data with | .trace d .. => d.cls == `diag || d.cls == `theorem || (d.cls == `simp && !d.collapsed) | _ => false

abbrev Used := Std.TreeMap (Nat × String) (Std.TreeMap String Nat) fun a b => (compare a.1 b.1).then (compare a.2 b.2)

/-- one message of counters: every section, every name in it; of other libraries only what `simp` used -/
def count (mine : Name → Bool) (u : Used) (m : Message) : BaseIO Used := do
  let mut u := u
  let .trace _ _ ss := plain m.data | return u
  let ctx? : Option PPContext := match m.data with | .withContext c _ => some { env := c.env, mctx := c.mctx, lctx := c.lctx, opts := c.opts } | .withNamingContext _ (.withContext c _) => some { env := c.env, mctx := c.mctx, lctx := c.lctx, opts := c.opts } | _ => none
  for s in ss do
    let .trace d h xs := plain s | continue
    let head := "".intercalate ((← words ctx? h).toList.map (·.2))
    let some (_, k) := sections.find? (head.startsWith ·.1) | continue
    let k := if d.cls == `kernel then "k" else k
    for x in xs do
      let .trace _ w _ := plain x | continue
      let ws ← words ctx? w
      let some (nm, n) := ws[0]? | continue
      if k == "s" || mine nm then
        let c := ((ws.toList.drop 1).findSome? fun (_, t) => (t.splitOn " ").findSome? (·.toNat?)).getD 1
        u := u.alter (m.pos.line, k) fun o => some ((o.getD {}).alter n fun o => some (o.getD 0 + c))
  return u

/-- the names of the syntax in `s`: a notation, a macro or a tactic of gln has a constant of that name -/
partial def kinds (s : Syntax) (a : NameSet) : NameSet := match s with
  | .node _ k xs => xs.foldl (fun a x => kinds x a) (a.insert k)
  | _ => a

partial def expansions (t : InfoTree) (f : Syntax → StateM (Nat × NameSet) Unit) : StateM (Nat × NameSet) Unit := match t with
  | .context _ t => expansions t f
  | .node i cs => do
    match i with | .ofMacroExpansionInfo m => f m.output | .ofCommandInfo c => f c.stx | _ => pure ()
    for c in cs do expansions c f
  | .hole _ => pure ()

partial def strip (t : Language.SnapshotTree) : Language.SnapshotTree :=
  let l := t.element.diagnostics.msgLog
  { element := { t.element with diagnostics := { t.element.diagnostics with msgLog := { l with unreported := l.unreported.foldl (fun a m => if isCount m then a else a.push m) {} } } }
    children := t.children.map fun c => .finished c.stx? (strip c.get) }

/-- A text as a whole or not at all. `IO.FS.writeFile` closes without asking, so on a full disk the end is missing and nobody hears of it; `flush` asks. -/
def writeWhole (to text : String) : IO Unit := do
  try IO.FS.withFile (to ++ ".new") .write fun h => do h.putStr text; h.flush
  catch e => (try IO.FS.removeFile (to ++ ".new") catch _ => pure ()); throw e
  IO.FS.rename (to ++ ".new") to

def writeUsed (b : LBase) (env : Environment) (fm : FileMap) (all : Array Language.Snapshot) (to : String) : IO Unit := do
  let base := b.env.header.modules.size
  let mine n := match env.const2ModIdx[n]? with | some i => i.toNat ≥ base | none => env.constants.map₂.contains n
  let mut u : Used := {}
  for s in all do
    for m in s.diagnostics.msgLog.unreported do if isCount m then u ← count mine u m
    if let some t := s.infoTree? then
      let line := match t.findInfo? (·.stx.getPos?.isSome) with | some i => (fm.toPosition (i.stx.getPos?.getD 0)).line | none => 0
      let ns := ((expansions t fun s => modify fun (l, a) => (l, kinds s a)).run (line, {})).2.2
      for n in ns.toList do if mine n then u := u.alter (line, "n") fun o => some ((o.getD {}).insert (toString n) 1)
  writeWhole to (u.foldl (fun s (l, k) ns => s ++ s!"{l}\t{k}\t{" ".intercalate (ns.toList.map fun (n, c) => if c == 1 then n else s!"{n}*{c}")}\n") "")

structure Job where
  path : String
  mod : Name
  opts : Options
  olean : String
  ilean : String
  index : Bool

/-- `Lean.Server.findModuleRefs` for `localVars := false`, but with the list of module names made once per file; Lean 4.34 makes it anew for every reference -/
def findRefs (env : Environment) (text : FileMap) (trees : Array InfoTree) : Server.ModuleRefs := Id.run do
  let names := env.header.moduleNames
  let main := env.header.mainModule
  let modOf (e : Environment) (n : Name) : Option Name := match e.getModuleIdxFor? n with | none => some main | some i => names[i]?
  let const (e : Environment) (n : Name) : Option Lsp.RefIdent := (modOf e n).map fun m => .const m.toString n.toString
  let identOf (ci : ContextInfo) : Info → Option (Lsp.RefIdent × Bool)
    | .ofTermInfo ti => match ti.expr with
      | .const n .. => (const ci.env n).map (·, ti.isBinder)
      | .fvar id => some (.fvar main.toString id.name.toString, ti.isBinder)
      | _ => none
    | .ofFieldInfo fi => (const ci.env fi.projName).map (·, false)
    | .ofOptionInfo oi => (const ci.env oi.declName).map (·, false)
    | .ofDocElabInfo dei => (const ci.env dei.name).map (·, false)
    | _ => none
  let found : Array Server.Reference := Id.run <| StateT.run' (s := #[]) do
    for tree in trees do
      tree.visitM' (postNode := fun ci info _ => do
        let some (ident, isBinder) := identOf ci info | return
        let some range := info.range? | return
        if info.stx.getHeadInfo matches .original .. then
          modify (·.push { ident, range := range.toLspRange text, stx := info.stx, ci, info, isBinder }))
    get
  let refs := Server.dedupReferences (Server.combineIdents trees found)
  (refs.filter fun | { ident := .fvar .., .. } => false | _ => true).foldl (init := Std.TreeMap.empty) fun m r => m.addRef r

/-- `error`, a tab and the first three errors in one line: `lean` alone compiles the file again and may be content with it, then nobody else has the reason -/
def firstErrors (snaps : Language.SnapshotTree) : IO String := do
  let es ← ((snaps.getAll.flatMap (·.diagnostics.msgLog.toArray)).filter (·.severity matches .error)).toSubarray 0 3 |>.toArray.mapM (·.toString)
  return "error\t" ++ ((" | ".intercalate es.toList).map fun c => if c == '\n' || c == '\t' || c == '\r' then ' ' else c).take 1500

/-- the steps of `lean` after the imports (`Lean.Elab.runFrontend`), messages as a text; none: an error -/
unsafe def one (b : LBase) (j : Job) : IO (Except String (Nat × String)) := do
  let ic := Parser.mkInputContext (← IO.FS.readFile j.path) j.path
  let (h, ps, ms) ← Parser.parseHeader ic
  if HeaderSyntax.isModule h then return .error "module"
  let t ← IO.monoMsNow
  let opts := Elab.async.setIfNotSet (Lean.internal.cmdlineSnapshots.setIfNotSet j.opts true) true
  let opts := if j.index then ((opts.insert `diagnostics (.ofBool true)).insert `diagnostics.threshold (.ofNat 0)).insert `diagnostics.threshold.proofSize (.ofNat 1000000000) else opts
  let env ← match ← mkEnv b j.mod (headerToImports h) opts with | .ok e => pure e | .error e => return .error e
  let te := (← IO.monoMsNow) - t
  let cs := Command.mkState (env.setMainModule j.mod) ms opts
  let r ← IO.processCommandsIncrementally ic ps { cs with infoState.enabled := true } none
  let snaps := Language.toSnapshotTree r.initialSnap
  if r.commandState.messages.hasErrors then return .error (← firstErrors snaps)
  let raw := snaps
  let snaps := if j.index then strip snaps else snaps
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  if ← IO.withStdout (.ofBuffer buf) (snaps.runAndReport opts) then return .error (← firstErrors snaps)
  let env ← Linter.recordLints ic.fileMap r.commandState.env (collectCommandLints snaps none #[])
  if j.ilean != "" then
    let trees := snaps.getAll.flatMap (match ·.infoTree? with | some t => #[t] | _ => #[])
    let (references, decls) ← (findRefs env ic.fileMap trees).toLspModuleRefs
    let il : Lean.Server.Ilean := { module := j.mod, directImports := Server.collectImports h, references, decls }
    writeWhole j.ilean (Json.compress (toJson il))
  writeModule env (j.olean ++ ".new"); IO.FS.rename (j.olean ++ ".new") j.olean
  if j.index && j.ilean != "" then
    try writeUsed b env ic.fileMap raw.getAll ((j.ilean.dropEnd 6).toString ++ ".used") catch e => IO.eprintln s!"{j.mod}: no index: {e}"
  return .ok (te, (String.fromUTF8? (← buf.get).data).getD "")

/-- `RssAnon` in MB in the text of /proc/self/status. From 10,000,000 kB on no blank stands before the number, only the tab. A text without a number is an error, never 0. -/
def anonMB (t : String) : Except String Nat := do
  let some l := (t.splitOn "\n").find? (·.startsWith "RssAnon:") | throw "no RssAnon"
  match (((l.drop 8).toString.replace "\t" " ").splitOn " ").filter (· ≠ "") with
  | [n, "kB"] => match n.toNat? with | some n => return n / 1024 | none => throw s!"not a number: {l}"
  | _ => throw s!"not read: {l}"

def ownMB : IO Nat := do IO.ofExcept (anonMB (← IO.FS.readFile "/proc/self/status"))

/-- processor time of the process so far, in 1/100 s -/
def ticks : IO Nat := do
  let f := (((← IO.FS.readFile "/proc/self/stat").splitOn ") ").getLast!).splitOn " "
  return (f[11]!).toNat! + (f[12]!).toNat!

structure Clock where
  last : Nat := 0
  open_ : Std.HashMap Name Float := {}

/-- what the process has used since the last call goes in equal parts to the files that are open -/
def share : StateRefT Clock IO Unit := do
  let n ← ticks; let s ← get
  let d := (n - s.last).toFloat / 100 / s.open_.size.toFloat
  set { s with last := n, open_ := s.open_.map fun _ x => x + d }

@[extern "lean_internal_set_thread_stack_size"] opaque setStack (sz : USize) : BaseIO Unit
@[extern "worker_quit"] opaque quitAtOnce (u : USize) : BaseIO Bool   -- memo.c: an `exit` in any thread ends the process at once

public unsafe def main (a : List String) : IO UInt32 := do
  if let "--anon" :: f :: _ := a then IO.println (← IO.ofExcept (anonMB (← IO.FS.readFile f))); return 0   -- for the trap: what `ownMB` makes of such a text
  unless ← quitAtOnce 0 do throw (IO.userError "no handler for the end of the process")
  discard ownMB   -- a system where it cannot be read is seen at the start
  let base := a.head!.toName
  if let some k := a[1]? then setStack (USize.ofNat (k.toNat! / 4 * 4 * 1024))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- Lean keeps three tables for `+suggestions` once per process and writes numbers from them into every `.olean`: here the first file would fix them for all. Empty: every file gives the same `.olean` in any order. gln never asks for suggestions.
  LibrarySuggestions.symbolFrequencyMapRef.set (some {}); LibrarySuggestions.localSymbolFrequencyMapRef.set (some {}); LibrarySuggestions.SineQuaNon.sineQuaNonTriggersRef.set (some {})
  let env ← importModules #[{ module := base }] {} 0 (loadExts := true) (leakEnv := true)
  -- room for the files' own names: a map that is nearly full is otherwise rebuilt, every node of it, for every file  (`const2ModIdx` has room for 240,000 more as it is.)
  let k := env.base.private
  let n := k.constants.map₁.size + 400000
  let m1 := k.constants.map₁.fold (fun m a i => m.insert a i) (Std.HashMap.emptyWithCapacity n)
  let n2i := k.header.moduleName2Idx.fold (fun m a i => m.insert a i) (Std.HashMap.emptyWithCapacity (k.header.moduleName2Idx.size + 10000))
  let env : Environment := { env with base.private := { k with constants := { k.constants with map₁ := m1 }, header := { k.header with moduleName2Idx := n2i } } }
  let ext ← persistentEnvExtensionsRef.get
  -- same contents, fewer objects: every empty row and every empty table once, the side tables one with the main table where they are equal, the cells of the two large maps in the order of their buckets
  let none_ : Array EnvExtensionEntry := Array.mkEmpty 0
  let blank : Table := Array.replicate env.header.modules.size none_
  let each (st : Array EnvExtensionState) (f : Nat → Table → Table) : Array EnvExtensionState := (Array.range ext.size).foldl (init := st) fun st j =>
    let e := (ext[j]!).toEnvExtension; if e.idx ≥ st.size then st else e.modifyStateImpl st fun s => { s with importedEntries := f j s.importedEntries }
  let tidy (_ : Nat) (t : Table) : Table := if t.size == blank.size && t.all (·.isEmpty) then blank else t.map fun a => if a.isEmpty then none_ else a
  let k := env.base.private
  let main := each k.extensions tidy
  let alike (st : Array EnvExtensionState) : Array EnvExtensionState := each (each st tidy) fun j t =>
    let m := table ext main j; if t.size == m.size && (t.zip m).all fun (a, b) => unsafe ptrAddrUnsafe a == ptrAddrUnsafe b then m else t
  let again {α : Type} (m : Std.HashMap Name α) : Std.HashMap Name α := m.fold (fun m a i => m.insert a i) (Std.HashMap.emptyWithCapacity (m.inner.1.buckets.size * 3 / 4))
  let c2m := again k.const2ModIdx
  let env : Environment := { env with
    base.private := { k with constants := { k.constants with map₁ := again k.constants.map₁ }, const2ModIdx := c2m, extensions := main, irBaseExts := alike k.irBaseExts }
    base.public := { env.base.public with const2ModIdx := c2m }
    serverBaseExts := alike env.serverBaseExts }
  let b : LBase := { env, blank, none_, root := base, below := env.header.moduleData.map fun d => d.imports.filterMap fun i => (env.header.moduleName2Idx[i.module]?).map (·.toNat),
                        have_ := env.header.modules.foldl (fun s m => s.insert m.module) {},
                        idx := ext.foldl (fun m e => m.insert e.name m.size) {},
                        scp := (← scopedEnvExtensionsRef.get).foldl (fun m e => m.insert e.ext.name e) {} }
  let b ← Runtime.markPersistent b
  let index := (← IO.getEnv "INDEX") == some "1"
  Memo.install   -- MEMO=1: instance searches remembered in each file (Memo.lean); without MEMO nothing happens here
  let clock ← Std.Mutex.new ({ last := ← ticks } : Clock)
  let inp ← IO.getStdin; let out ← IO.getStdout
  let mut ts := #[]
  repeat
    let l := (← inp.getLine).trimAsciiEnd.toString ++ "\t"
    let p :: m :: o :: ol :: il :: _ := l.splitOn "\t" | break
    let mut opts : Options := {}
    for d in (o.splitOn ",").filter (· ≠ "") do
      let [k, v] := d.splitOn "=" | continue
      opts := opts.insert k.toName (match v with | "true" => .ofBool true | "false" => .ofBool false | _ => match v.toNat? with | some n => .ofNat n | none => .ofString v)
    let j : Job := { path := p, mod := m.toName, opts, olean := ol, ilean := il, index }
    clock.atomically do share; modify fun s => { s with open_ := s.open_.insert j.mod 0 }
    ts := (← ts.filterM fun t => return !(← IO.hasFinished t)).push (← IO.asTask (prio := .dedicated) do
      let r ← try one b j catch e => pure (.error ("not possible here: " ++ toString e))
      clock.atomically do
        Memo.dropFile j.mod   -- MEMO_WATCH: says on stderr how the watched answers went. Under the lock: the counter is one for all files, so whatever it holds is said before the line of any file
        share; let cpu := (← get).open_.getD j.mod 0; modify fun s => { s with open_ := s.open_.erase j.mod }
        let (s, te, msg) := match r with | .ok (te, msg) => ("ok", te, msg) | .error e => ("alone", 0, e)
        let mb ← try toString <$> ownMB catch e => pure s!"? {e}"   -- build.py stops at anything but a number
        out.putStrLn s!"@@\t{m}\t{s}\t{cpu}\t{mb}\t{te}\t{(Json.str msg).compress}"; out.flush)
  for t in ts do discard <| IO.wait t
  IO.Process.exit 0
