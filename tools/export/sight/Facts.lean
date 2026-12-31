import Lean
/-! What compiled modules bring to every file that sees them, for `export sight`.
`facts library MODULE..`: MODULE<tab>IMPORT.. for these and all below them.
`facts MODULE..`: per module `name N`, `alias N`, `space NS`, `acts EXTENSION SCOPE|- WHAT KEY..`; for names `also N LIBRARY-MODULE`, and `type P` where P, in front of
the last part of a name, is a constant of the library. An extension that is not known to be harmless acts always (no KEY). LEAN_PATH: where the modules are. -/
open Lean

/-- Data about declarations of the module itself: a file that does not name them never asks for it. -/
def harmless : List String := [
  "declRangeExt", "docStringExt", "moduleDocExt", "noConfusionExt", "auxRecExt", "protectedExt", "projectionFnInfoExt", "structureExt", "classExtension", "noncomputableExt", "reducibilityCore",
  "privateConstKindsExt", "exportedAxiomsExt", "extraModUses", "modPkgExt", "deprecatedModuleExt", "defeqAttr", "backwardDefeqAttr", "sineQueNon", "symbolFrequency", "lintLogExt", "sparseCasesOnExt",
  "sparseCasesOnInfoExt", "completionBlackListExt", "congrKindsExt", "eqnInfoExt", "recExt", "metaExt", "inlineAttrs", "elabAsElim", "namespacesExt",
  -- read only for a name that stands in the text, or by linters and `shake`
  "aliasExt", "indirectModUseExt", "declMetaExt", "deprecatedAttr", "machineApplicableDeprecated", "tagExt", "eqnOptionsExt"]

def quiet (n : Name) : Bool :=
  let last := n.getString!
  harmless.contains last || (`Lean.Compiler).isPrefixOf (privateToUserName n) || (`Lean.IR).isPrefixOf (privateToUserName n) || n == `Lean.Meta.Match.Extension.extension

def ofKeys (ks : Array Meta.DiscrTree.Key) : List Name := ks.toList.filterMap fun | .const n _ => some n | .proj n .. => some n | _ => none
def ofHeads (hs : List HeadIndex) : List Name := hs.filterMap fun | .const n => some n | .proj n _ => some n | _ => none
def scope : ScopedEnvExtension.Entry α → String × α | .global a => ("-", a) | .scoped n a => (n.toString, a)

unsafe def entry (ext : Name) (e : EnvExtensionEntry) : String × String × List Name :=
  if ext == ``Lean.Meta.instanceExtension then
    let (s, i) := scope (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry); (s, toString (i.globalName?.getD .anonymous), ofKeys i.keys)
  else if ext == ``Lean.Meta.simpExtension then
    let (s, i) := scope (unsafeCast e : ScopedEnvExtension.Entry Meta.SimpEntry)
    match i with
    | .thm t => (s, toString t.origin.key, ofKeys t.keys)
    | .toUnfold n | .toUnfoldThms n _ => (s, toString n, [n])
  else if ext == `Lean.Meta.Ext.extExtension then
    let (s, i) := scope (unsafeCast e : ScopedEnvExtension.Entry Meta.Ext.ExtTheorem); (s, toString i.declName, ofKeys i.keys)
  else if ext == ``Lean.Meta.Grind.grindExt then
    let (s, i) := scope (unsafeCast e : ScopedEnvExtension.Entry Meta.Grind.Entry)
    match i with
    | .ext n => (s, toString n, []) | .funCC n | .cases n _ => (s, toString n, [n])
    | .ematch t => (s, toString t.origin.key, ofHeads t.symbols) | .inj t => (s, toString t.origin.key, ofHeads t.symbols)
  else if ext == ``Lean.Parser.parserExtension then
    let (s, i) := scope (unsafeCast e : ScopedEnvExtension.Entry Parser.ParserExtension.Entry)
    match i with
    | .token t => (s, t.trimAscii.toString, [])
    | .parser .. | .kind _ => ("-", "", []) -- its words are entries of their own
    | _ => ("-", "?", [])
  else ("-", "?", [])

def find (path : SearchPath) (m : Name) : IO System.FilePath := do
  let some f ← path.findWithExt "olean" m | throw (IO.userError s!"not compiled: {m}")
  return f

/-- With the parts that only files outside the module system see. -/
def load (path : SearchPath) (m : Name) : IO ModuleData := do
  let f ← find path m
  let parts := #[f, f.addExtension "server", f.addExtension "private"]
  if ← parts[2]!.pathExists then
    let some d := (← readModuleDataParts parts).back? | throw (IO.userError "no part")
    return d.1
  return (← readModuleData f).1

partial def below (path : SearchPath) (todo : List Name) (done : Std.HashMap Name ModuleData) : IO (Std.HashMap Name ModuleData) := do
  match todo with
  | [] => return done
  | m :: rest => if done.contains m then below path rest done else
    let d := (← readModuleData (← find path m)).1
    below path (d.imports.toList.map (·.module) ++ rest) (done.insert m d)

unsafe def main (args : List String) : IO Unit := do
  let path := System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "") ++ [(← Lean.findSysroot) / "lib" / "lean"]
  let out ← IO.getStdout
  match args with
  | "library" :: ms =>
    for (m, d) in ← below path (ms.map String.toName) {} do out.putStrLn ("\t".intercalate (toString m :: d.imports.toList.map (toString ·.module)))
  | _ =>
    let (ms, library) := args.span (· ≠ "--library")
    let mut names : Std.HashSet Name := {}
    let mut parents : Std.HashSet Name := {}
    let own := Std.HashSet.ofList (ms.map String.toName)
    for m in ms do
      let d ← load path m.toName
      out.putStrLn s!"{m}\tread"
      for n in d.constNames do
        if !isPrivateName n then
          out.putStrLn s!"{m}\tname\t{n.toString false}"; names := names.insert n; parents := parents.insert n.getPrefix
      for (ext, es) in d.entries do
        if ext.getString! == "namespacesExt" then for e in es do out.putStrLn s!"{m}\tspace\t{(unsafeCast e : Name).toString false}"
        else if ext.getString! == "aliasExtension" then for e in es do out.putStrLn s!"{m}\talias\t{(unsafeCast e : Name × Name).1.toString false}"
        else if !quiet ext then
          for e in es do
            let (s, what, keys) := entry ext e
            if what == "" then continue
            out.putStrLn ("\t".intercalate ([m, "acts", (privateToUserName ext).toString false, s, what] ++ keys.map (·.toString false)))
    for (m, d) in ← below path ((library.drop 1).map String.toName) {} do
      if !own.contains m then
        for n in d.constNames do
          if names.contains n then out.putStrLn s!"{m}\talso\t{n.toString false}"
          if parents.contains n then out.putStrLn s!"{m}\ttype\t{n.toString false}"
