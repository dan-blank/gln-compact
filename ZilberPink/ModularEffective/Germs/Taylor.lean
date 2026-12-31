import Mathlib
import ZilberPink.ModularEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.A

open Filter Topology MvPolynomial

variable {C : IntermediateField ℚ ℂ} {ι : Type}

inductive IsGeneratedGerm (C : IntermediateField ℚ ℂ) {ι : Type} (f : ι → ℂ → ℂ) : (ℂ → ℂ) → Prop
  | const (c : C) : IsGeneratedGerm C f fun _ => (c : ℂ)
  | gen (i : ι) : IsGeneratedGerm C f (f i)
  | add {g h : ℂ → ℂ} : IsGeneratedGerm C f g → IsGeneratedGerm C f h → IsGeneratedGerm C f fun s => g s + h s
  | mul {g h : ℂ → ℂ} : IsGeneratedGerm C f g → IsGeneratedGerm C f h → IsGeneratedGerm C f fun s => g s * h s
  | inv {g : ℂ → ℂ} : IsGeneratedGerm C f g → g 0 ≠ 0 → IsGeneratedGerm C f fun s => (g s)⁻¹
  | congr {g h : ℂ → ℂ} : IsGeneratedGerm C f g → g =ᶠ[𝓝 0] h → IsGeneratedGerm C f h

theorem IsGeneratedGerm.nat {f : ι → ℂ → ℂ} (n : ℕ) : IsGeneratedGerm C f fun _ => (n : ℂ) :=
  (IsGeneratedGerm.const (n : C)).congr (Eventually.of_forall fun s => by simp)

theorem IsGeneratedGerm.pow {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : IsGeneratedGerm C f g) (n : ℕ) : IsGeneratedGerm C f fun s => g s ^ n := by
  induction n with
  | zero => exact (IsGeneratedGerm.nat 1).congr (Eventually.of_forall fun s => by simp)
  | succ n ih => exact (ih.mul h).congr (Eventually.of_forall fun s => by simp [pow_succ])

end ModularEffective.A
