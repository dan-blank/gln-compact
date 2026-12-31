import Mathlib
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem valuation_aut_lt_one_iff (O : ValuationSubring A) (σ : A ≃ₐ[L] A)
    (hσ : ∀ x, σ x ∈ O ↔ x ∈ O) (x : A) :
    O.valuation (σ x) < 1 ↔ O.valuation x < 1 := by
  rw [PadicSections.K.S3ValT.vlt (L := A), PadicSections.K.S3ValT.vlt (L := A), ← map_inv₀, hσ,
    map_eq_zero_iff _ σ.injective]

theorem root_of_unity_eq_algebraMap_primitive_pow {n : ℕ} (hn : 0 < n) {ζL : L}
    (hζ : IsPrimitiveRoot (algebraMap L A ζL) n) {ξ : A} (hξ : ξ ^ n = 1) :
    ∃ j, ξ = algebraMap L A (ζL ^ j) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact ⟨j, by rw [map_pow, hj]⟩

theorem algEquiv_fixes_root_of_principal_unit (O : ValuationSubring A) (σ : A ≃ₐ[L] A)
    (hσ : ∀ x, σ x ∈ O ↔ x ∈ O) {n : ℕ} (hn : 0 < n) {ζL : L}
    (hζ : IsPrimitiveRoot (algebraMap L A ζL) n)
    (hv1 : ∀ j, O.valuation (algebraMap L A (ζL ^ j)) = 1)
    (hk : ∀ j, O.valuation (algebraMap L A (ζL ^ j) - 1) < 1 → ζL ^ j = 1)
    {r : A} {u : L} (hr : r ^ n = algebraMap L A u)
    (hu : O.valuation (algebraMap L A u - 1) < 1) : σ r = r := by
  classical
  have hr0 : r ≠ 0 := by
    intro h0
    rw [← hr, h0, zero_pow hn.ne', zero_sub, Valuation.map_neg, map_one] at hu
    exact lt_irrefl _ hu
  obtain ⟨ξ, hξs, hξv⟩ : ∃ ξ ∈ nthRootsFinset n (1 : A), O.valuation (r - ξ) < 1 := by
    by_contra H
    push Not at H
    have hp := congrArg (Polynomial.eval r) (X_pow_sub_one_eq_prod hn hζ)
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at hp
    have h1 : 1 ≤ O.valuation (r ^ n - 1) := by
      rw [hp, map_prod]; exact Finset.one_le_prod' H
    rw [hr] at h1
    exact absurd hu (not_lt.mpr h1)
  obtain ⟨i, rfl⟩ := root_of_unity_eq_algebraMap_primitive_pow hn hζ ((mem_nthRootsFinset hn 1).1 hξs)
  have hvr : O.valuation r = 1 := by
    have h2 := Valuation.map_add_eq_of_lt_left O.valuation (x := algebraMap L A (ζL ^ i))
      (y := r - algebraMap L A (ζL ^ i)) (by rw [hv1]; exact hξv)
    rw [add_sub_cancel, hv1] at h2
    exact h2
  have hρn : (σ r / r) ^ n = 1 := by
    rw [div_pow, ← map_pow, hr, AlgEquiv.commutes, div_self]
    rw [← hr]; exact pow_ne_zero _ hr0
  obtain ⟨j, hj⟩ := root_of_unity_eq_algebraMap_primitive_pow hn hζ hρn
  have hσr : σ r = algebraMap L A (ζL ^ j) * r := by
    rw [← hj, div_mul_cancel₀ _ hr0]
  have hdiff : O.valuation (σ r - r) < 1 := by
    have e : σ r - r = σ (r - algebraMap L A (ζL ^ i)) - (r - algebraMap L A (ζL ^ i)) := by
      rw [map_sub, AlgEquiv.commutes]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hξv)
    exact (valuation_aut_lt_one_iff O σ hσ _).2 hξv
  have hj1 : ζL ^ j = 1 := by
    apply hk
    have e : σ r - r = (algebraMap L A (ζL ^ j) - 1) * r := by rw [hσr]; ring
    rw [e, map_mul, hvr, mul_one] at hdiff
    exact hdiff
  rw [hσr, hj1, map_one, one_mul]

end G
end PadicSections

end
