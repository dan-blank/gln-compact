module
import all Lean.Environment
public import Lean
open Lean
/-! The few questions asked.c puts to Lean itself. No constant of a module here (nothing to initialise). -/
@[export ask_mod] public def askMod (env : Kernel.Environment) (n : Name) : Name := match env.const2ModIdx[n]? with
  | some i => match env.header.modules[i.toNat]? with | some m => m.module | none => .anonymous
  | none => .anonymous
@[export ask_ns] public def askNs (env : Environment) (n : Name) : Bool := env.isNamespace n
@[export ask_str] public def askStr (n : Name) : String := toString n
@[export ask_main] public def askMain (env : Kernel.Environment) : Name := env.header.mainModule
@[export ask_hb] public def askHb : BaseIO Nat := IO.getNumHeartbeats
@[export ask_sethb] public def askSetHb (n : Nat) : BaseIO Unit := IO.setNumHeartbeats n
