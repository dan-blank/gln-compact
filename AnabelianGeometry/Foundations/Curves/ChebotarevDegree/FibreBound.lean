import Mathlib
import AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import AnabelianGeometry.Foundations.Curves.MovingPoints.Admissibility

noncomputable section
namespace PadicSections
namespace G
namespace ChebotarevPoleDivisor
open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem const_lt (V : HPlace k F) (c : k) (h : V.1.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra hc
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h2 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le h h1
  rw [h2] at h3; exact lt_irrefl _ h3

end ChebotarevPoleDivisor
end G
end PadicSections
