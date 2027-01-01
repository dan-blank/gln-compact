import Mathlib
import AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.WildCovers.NonTorsion.LocalData

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inL_iff_neg_le_divisor (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {H D : HDiv k F}
    (hH : IsDivOf k F f H) : InL D f ↔ ∀ V, -D V ≤ H V := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hunif V
    have := h V t ht
    rw [hH V t ht] at this
    exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V ht) ht.1).1 this
  · intro h V t ht
    rw [hH V t ht]
    exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V ht) ht.1).2 (h V)

end G
end PadicSections
