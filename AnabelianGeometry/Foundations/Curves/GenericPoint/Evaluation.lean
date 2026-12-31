import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem valueAtPlace₂_uniq (V : HPlace k F) {g : F} {a b : k} (ha : V.1.valuation (g - algebraMap k F a) < 1)
    (hb : V.1.valuation (g - algebraMap k F b) < 1) : a = b := by
  by_contra hab
  have h1 : V.1.valuation (algebraMap k F (b - a)) = 1 := PadicSections.V.CPDeg1_vconst V (sub_ne_zero.2 (Ne.symm hab))
  have h2 : algebraMap k F (b - a) = (g - algebraMap k F a) - (g - algebraMap k F b) := by
    rw [map_sub]; ring
  rw [h2] at h1
  have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)
  rw [h1] at this
  exact lt_irrefl _ this

end G
end PadicSections

end
