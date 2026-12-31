import Mathlib
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.SimpleRootUniqueness

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem valuation_ringEquiv_lt_one_of_mem_iff {M : Type} [Field M] {W W' : ValuationSubring M} (σ : M ≃+* M)
    (hσ : ∀ x, σ x ∈ W' ↔ x ∈ W) {x : M} (hx : W.valuation x < 1) : W'.valuation (σ x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hx ⊢
  rcases hx with h | h
  · left; rw [h, map_zero]
  · right
    rw [← map_inv₀, hσ]
    exact h

theorem valuation_eq_one_of_sub_const_lt_one₃ {M A : Type} [Field M] [Field A] (W : ValuationSubring M) (αA : A →+* M)
    (hA : ∀ a, αA a ∈ W) {m : M} {a : A} (ha : a ≠ 0) (h : W.valuation (m - αA a) < 1) :
    W.valuation m = 1 := by
  have h1 : W.valuation (αA a) = 1 := by
    apply le_antisymm ((W.valuation_le_one_iff _).2 (hA a))
    have h2 := (W.valuation_le_one_iff _).2 (hA a⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hne : W.valuation (αA a) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero αA).2 ha)
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2
  rw [← h1]
  exact Valuation.map_eq_of_sub_lt _ (by rw [h1]; exact h)

theorem mem_of_valuation_sub_const_lt_one {M A : Type} [Field M] [Field A] (W : ValuationSubring M) (αA : A →+* M)
    (hA : ∀ a, αA a ∈ W) {m : M} {a : A} (h : W.valuation (m - αA a) < 1) : m ∈ W := by
  have hm : m - αA a ∈ W := (W.valuation_le_one_iff _).1 h.le
  simpa using W.add_mem _ _ hm (hA a)

end G
end PadicSections
