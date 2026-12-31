import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.AlgebraicResidues
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow
import AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.PlacesAndDivisors
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_comap_lt_one_iff₁₆ {K E : Type} [Field K] [Field E] (f : K →+* E)
    (W : ValuationSubring E) (y : K) :
    (W.comap f).valuation y < 1 ↔ W.valuation (f y) < 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hy' : f y ≠ 0 := (_root_.map_ne_zero f).2 hy
    rw [valuation_lt_one_iff_inv_notMem₁₀ _ hy, valuation_lt_one_iff_inv_notMem₁₀ _ hy', ValuationSubring.mem_comap, map_inv₀]

theorem valuation_map_lt_one_of_stabilizes {E F : Type} [Field E] [Field F] [Algebra F E] (W : ValuationSubring E)
    (σ : E ≃ₐ[F] E) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) {x : E} (hx : W.valuation x < 1) :
    W.valuation (σ x) < 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have h0' : σ x ≠ 0 := (_root_.map_ne_zero σ).2 h0
    rw [valuation_lt_one_iff_inv_notMem₁₀ _ h0] at hx
    rw [valuation_lt_one_iff_inv_notMem₁₀ _ h0', ← map_inv₀, hσ]
    exact hx

end G
end PadicSections

end
