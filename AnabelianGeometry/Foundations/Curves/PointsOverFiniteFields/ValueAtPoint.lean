import Mathlib
import AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.KummerWords
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.ValuationSubrings
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G
namespace PointValuationBasics

theorem lt_one_iff_mem {E : Type} [Field E] (P : ValuationSubring E) {a : E} (ha : a ≠ 0) :
    P.valuation a < 1 ↔ a ∈ P ∧ a⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < P.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
  rw [inv_le_one₀ h0, not_le]
  constructor
  · intro h; exact ⟨h.le, h⟩
  · rintro ⟨-, h⟩; exact h

theorem val_lt_one_iff {F E : Type} [Field F] [Field E] (φ : F →+* E) {P : ValuationSubring F}
    {Q : ValuationSubring E} (h : Q.comap φ = P) (a : F) :
    P.valuation a < 1 ↔ Q.valuation (φ a) < 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha' : φ a ≠ 0 := (map_ne_zero φ).2 ha
  rw [lt_one_iff_mem P ha, lt_one_iff_mem Q ha', ← map_inv₀, map_mem_iff_of_comap_eq φ h, map_mem_iff_of_comap_eq φ h]

end PointValuationBasics
end G
end PadicSections
