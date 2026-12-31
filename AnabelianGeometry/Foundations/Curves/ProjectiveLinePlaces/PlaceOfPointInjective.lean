import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFamily

noncomputable section

namespace PadicSections
namespace G
namespace PointPlaceInjectivity

open HR ProjectiveLineFamily B

variable {k' : Type} [Field k']

theorem const_mem (V : HPlace k' (RatFunc k')) (c : k') : algebraMap k' (RatFunc k') c ∈ V.1 := V.2.1 c

theorem val_const (V : HPlace k' (RatFunc k')) {c : k'} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k' (RatFunc k') c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap k' (RatFunc k') c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; simpa using hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem overPt_none_iff (V : HPlace k' (RatFunc k')) :
    OverPt (none : Option k') V ↔ (RatFunc.X : RatFunc k') ∉ V.1 := by
  show 1 < V.1.valuation _ ↔ _
  rw [← ValuationSubring.valuation_le_one_iff, not_le]

end PointPlaceInjectivity
end G
end PadicSections
