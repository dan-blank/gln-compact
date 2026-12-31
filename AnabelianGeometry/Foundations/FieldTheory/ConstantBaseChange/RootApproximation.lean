import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.RootsOfUnityValuation

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem valuation_eq_one_iff_mem_and_inv_mem₂₀ {M : Type} [Field M] (v : ValuationSubring M) (x : M) (hx : x ≠ 0) :
    v.valuation x = 1 ↔ x ∈ v ∧ x⁻¹ ∈ v := by
  rw [← v.valuation_le_one_iff, ← v.valuation_le_one_iff, map_inv₀]
  have h4 : v.valuation x ≠ 0 := by simpa using hx
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h4)).1 h2)

theorem valuation_comap_eq_one_iff₄ {L M : Type} [Field L] [Field M] (f : L →+* M)
    (w : ValuationSubring M) (x : L) :
    (w.comap f).valuation x = 1 ↔ w.valuation (f x) = 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hfx : f x ≠ 0 := by simpa using hx
  rw [valuation_eq_one_iff_mem_and_inv_mem₂₀ _ _ hx, valuation_eq_one_iff_mem_and_inv_mem₂₀ _ _ hfx, ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀]

theorem two_le_natCard_field (k : Type) [Field k] [Finite k] : 2 ≤ Nat.card k := by
  have : Nontrivial k := inferInstance
  have := Finite.one_lt_card_iff_nontrivial.2 this
  omega

theorem pow_natCard_eq_self₂ {k : Type} [Field k] [Finite k] (x : k) : x ^ Nat.card k = x := by
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

end KummerReductionSourceData
end G
end PadicSections
