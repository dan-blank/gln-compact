import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev LevelIndex (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end Abc.ThetaFunction

namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def integralLift (b : LevelIndex n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end Abc.ThetaFunction
