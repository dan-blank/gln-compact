module
import all Lean.Environment
public import Lean
open Lean
set_option compiler.extract_closed false
/-! The few questions asked.c puts to Lean itself. No constant of a module here (nothing to initialise): so `extract_closed` is off. -/
@[export ask_mod] public def askMod (env : Kernel.Environment) (n : Name) : Name := match env.const2ModIdx[n]? with
  | some i => match env.header.modules[i.toNat]? with | some m => m.module | none => .anonymous
  | none => .anonymous
@[export ask_ns] public def askNs (env : Environment) (n : Name) : Bool := env.isNamespace n
@[export ask_str] public def askStr (n : Name) : String := toString n
@[export ask_main] public def askMain (env : Kernel.Environment) : Name := env.header.mainModule
@[export ask_hb] public def askHb : BaseIO Nat := IO.getNumHeartbeats
@[export ask_sethb] public def askSetHb (n : Nat) : BaseIO Unit := IO.setNumHeartbeats n

/-- the limit that `set_option maxHeartbeats n` sets, if this is one; 0: none -/
def limit? (s : Syntax) : Option Nat :=
  if s.getNumArgs ≥ 3 && s[0].isToken "set_option" && s[1].getId == `maxHeartbeats then s.getArgs.findSome? (·.isNatLit?) else none
partial def least (s : Syntax) (a : Option Nat) : Option Nat :=
  let a := match limit? s with | some 0 | none => a | some n => some (match a with | some m => min m n | none => n)
  match s with | .node _ _ as => as.foldl (fun a s => least s a) a | _ => a
/-- ASKED_BEATS, one command: `place end line TAB kind TAB name TAB|TAB limit TAB smallest limit inside`. `set_option .. in` before it counts for the limit, `.. in` of any kind is not its kind. -/
@[export ask_cmd] public partial def askCmd (stx : Syntax) (ctx : Elab.Command.Context) (st : Elab.Command.State) : String :=
  let rec go (s : Syntax) (n : Nat) : Syntax × Nat := if s.isOfKind ``Parser.Command.in then go s[2] ((limit? s[0]).getD n) else (s, n)
  let (s, n) := go stx (maxHeartbeats.get ((st.scopes.head?.map (·.opts)).getD {}))
  let k := if s.isOfKind ``Parser.Command.declaration then s[1].getKind else s.getKind
  let k := match k with | .str _ k => k | k => toString k
  let name := if k == "mutual" || k == "lemma" || s.isOfKind ``Parser.Command.declaration then match s.find? (·.isOfKind ``Parser.Command.declId) with | some d => toString d[0].getId | none => "" else ""
  let p := (stx.getPos?.getD ctx.cmdPos)
  s!"{p.byteIdx} {(stx.getTailPos?.getD p).byteIdx} {(ctx.fileMap.toPosition p).line}\t{k}\t{name}\t|\t{n}\t{match least s none with | some m => toString m | none => "-"}"
