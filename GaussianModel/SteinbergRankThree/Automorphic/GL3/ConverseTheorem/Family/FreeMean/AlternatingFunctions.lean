import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Free
open Finset Function Equiv

variable {n : ℕ} {Φ : (Fin n → ℤ) → ℂ} {ν : Fin n → ℤ}

def Alt (Φ : (Fin n → ℤ) → ℂ) : Prop := ∀ (σ : Perm (Fin n)) ν, Φ (ν ∘ σ) = (Perm.sign σ : ℤ) * Φ ν

theorem Alt.swap (h : Alt Φ) {a b : Fin n} (ne : a ≠ b) (ν) : Φ (ν ∘ Equiv.swap a b) = -Φ ν := by
  simp [h _ ν, Perm.sign_swap ne]

theorem Alt.injective (h : Alt Φ) (ne : Φ ν ≠ 0) : Injective ν := by
  intro a b e
  by_contra hab
  have h1 := h.swap hab ν
  rw [show ν ∘ Equiv.swap a b = ν from funext (Equiv.apply_swap_eq_self e)] at h1
  exact ne (by linear_combination h1 / 2)

def mulPowerSumAdjoint (j : ℕ) (Φ : (Fin n → ℤ) → ℂ) (ν : Fin n → ℤ) : ℂ := ∑ a, if 0 ≤ ν a then Φ (ν + Pi.single a (j : ℤ)) else 0

theorem single_comp (σ : Perm (Fin n)) (a : Fin n) (j : ℤ) : (Pi.single (σ a) j : Fin n → ℤ) ∘ σ = Pi.single a j := by
  ext i; simp [Pi.single_apply]

theorem Alt.mulPowerSumAdjoint_alternating (h : Alt Φ) (j) : Alt (mulPowerSumAdjoint j Φ) := fun σ ν => by
  simp only [Free.mulPowerSumAdjoint, mul_sum]
  refine Fintype.sum_equiv σ _ _ fun a => ?_
  rw [mul_ite, ← h, Pi.add_comp, single_comp, mul_zero]; rfl

end AutomorphicGLn.Family.Free
