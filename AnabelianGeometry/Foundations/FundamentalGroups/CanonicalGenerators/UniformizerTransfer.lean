import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.ConjugateStabilizers
import AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership

noncomputable section

namespace PadicSections
namespace G
namespace UniformizerValuationTransfer

open B UltralimitFunctionField

theorem val_lt_iff {F : Type} [Field F] (W : ValuationSubring F) {x : F} (hx : x ≠ 0) :
    W.valuation x < 1 ↔ x ∈ W ∧ x⁻¹ ∉ W := by
  have h0 : 0 < W.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, not_le]
  exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩

theorem val_eq_iff {F : Type} [Field F] (W : ValuationSubring F) {x : F} (hx : x ≠ 0) :
    W.valuation x = 1 ↔ x ∈ W ∧ x⁻¹ ∈ W := by
  have h0 : 0 < W.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]
  {Sf : Type} [Field Sf] [Algebra (UP U k) Sf] {iota : Sf →ₐ[UP U k] UP U L}
  {pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf}

end UniformizerValuationTransfer
end G
end PadicSections
