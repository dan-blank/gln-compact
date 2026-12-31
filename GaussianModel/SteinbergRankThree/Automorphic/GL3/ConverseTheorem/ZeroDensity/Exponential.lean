import Mathlib

noncomputable section
namespace AutomorphicGLn.Density
open PowerSeries
open Finset hiding mk
open scoped ComplexOrder

def expo (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | l + 1 => (∑ a : Fin (l + 1), expo g a * g (l - a)) / (l + 1)

variable {g : ℕ → ℂ} {ε : ℝ} {B : ℕ}

@[simp] theorem coeffOfLogDeriv_zero : expo g 0 = 1 := by rw [expo]

end AutomorphicGLn.Density
