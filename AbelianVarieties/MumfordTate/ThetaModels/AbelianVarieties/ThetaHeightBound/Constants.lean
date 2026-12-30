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

namespace Abc.FibrePower

open Module Function Set

def step (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (step e)^[n + 1] n

end Abc.FibrePower

section
open Abc.ThetaFunction
namespace Abc.ThetaBound

open FibrePower Module Function Set

def parameters (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def copies (k g N : ℕ) : ℕ := (parameters k g N + 1) * k + 2

def descentSize (k g N : ℕ) : ℕ :=
  parameters k g N + copies k g N * N ^ (2 * g) + copies k g N + k + 1

def degree (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (descentSize k g N) + copies k g N * N ^ (2 * g) * k + k

end Abc.ThetaBound

end
