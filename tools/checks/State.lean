import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
/-! State.lean - LIST ROOT ..: for each file, before every command, what Lean itself holds: scope headers, options, recursion depth.
Lean's own parser and its own elaborators for `namespace section end set_option open notation ..`; declarations and `variable` are parsed only. -/
open Lean Elab Command Parser

def ours : List Name := [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.set_option, ``Parser.Command.open]
def text (k : Name) : Bool :=
  k ∈ [``Parser.Command.notation, ``Parser.Command.mixfix, ``Parser.Command.syntax, ``Parser.Command.macro, ``Parser.Command.macro_rules, ``Parser.Command.syntaxAbbrev, ``Parser.Command.syntaxCat, ``Mathlib.Notation3.notation3]

def show' (stx : Syntax) (out : IO.Ref String) : CommandElabM Unit := do
  let s ← get
  let heads := s.scopes.reverse.tail!.map (·.header)
  let mut l : Array (String × String) := #[]
  for (n, v) in s.scopes.head!.opts do l := l.push (n.toString, toString v)
  let opts := (l.qsort (·.1 < ·.1)).map fun x => x.1 ++ "=" ++ x.2
  out.modify (· ++ s!"{stx.getPos?.get!.byteIdx}\t{"/".intercalate heads}\t{" ".intercalate opts.toList}\t{s.maxRecDepth}\n")

partial def visit (stx : Syntax) (out : IO.Ref String) : CommandElabM Unit := do
  if stx.getPos?.isNone then return
  let k := stx.getKind
  let last := stx.getArg (stx.getNumArgs - 1)
  let isIn := k == ``Parser.Command.in || stx.getNumArgs == 4 && stx[2].isToken "in"
  if isIn then
    elabCommand (← `(command| section))
    if k == ``Parser.Command.in then visit stx[0] out
    else
      show' stx out
      if stx[0].isToken "p2m_open" || stx[0].isToken "p2m_open " then elabCommand (← `(command| p2m_open $(⟨stx[1]⟩)))
      else elabCommand (← `(command| p2m_open_scoped $(⟨stx[1]⟩)))
    visit last out
    elabCommand (← `(command| end))
  else
    if k != ``Parser.Command.eoi then show' stx out
    if k ∈ ours || text k || ((stx[0].getAtomVal.startsWith "p2m_open")) then
      try elabCommand stx catch e => out.modify (· ++ s!"ERROR {← e.toMessageData.toString}\n")

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Mathlib}, {module := `AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand}] {} (trustLevel := 1024) (loadExts := true)
  for f in (← IO.FS.lines args[1]!) do
   for root in args.drop 2 do
    let input := mkInputContext (← IO.FS.readFile (root ++ "/" ++ f)) f
    let lines := (input.fileMap.source.splitOn "\n").toArray
    let (_, st, _) ← parseHeader input
    IO.println s!"FILE {root}\t{f}"
    let out ← IO.mkRef ""
    let mut st := st
    let mut cst := Command.mkState env {} {}
    let mut bad := 0
    repeat
      let sc := cst.scopes.head!
      let (cmd, st', msgs) := parseCommand input { env := cst.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } st {}
      st := st'
      for m in msgs.toList do
        if m.severity == .error then
          let at' := lines[m.pos.line - 1]!
          IO.println s!"BAD\t{m.pos.line}\t{(← m.data.toString).takeWhile (· != '\n')}\t{(at'.trimAscii.toString.take 200).toString}"
          bad := bad + 1
      let ctx : Command.Context := { fileName := f, fileMap := input.fileMap, snap? := none, cancelTk? := none }
      match ← ((visit cmd out).run ctx |>.run cst).toIO' with
      | .ok (_, s) =>
        for m in s.messages.toList do
          if m.severity == .error && cmd.getKind ∈ ours then out.modify (· ++ s!"ERROR {(← m.data.toString).takeWhile (· != '\n')}\n")
        cst := { s with messages := {} , infoState := {}, traceState := {} }
      | .error _ => out.modify (· ++ "ERROR\n")
      if isTerminalCommand cmd then break
    for l in ((← out.get).splitOn "\n") do if l.startsWith "ERROR" then IO.println l
    if bad > 0 then IO.println s!"PARSE {bad}"
    IO.println s!"DONE {root}\t{f}"
    (← IO.getStdout).flush
