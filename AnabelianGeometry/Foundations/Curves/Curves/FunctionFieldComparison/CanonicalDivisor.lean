import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.Divisors
import AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.CurveStructure
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace PadicSections
namespace K
namespace FunctionFieldComparison

open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

section

variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem place_uniformizer_valuation_pos {V : Place k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht.1)

end

section

variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem genus_eq_of_isGenus {g : ℕ} (hd : HasDiscreteRationalPlaces k F) (hg : B.IsGenus k F g) : gen k F = g := by
  have := eq_genus_of_isRiemannGenus (isGenus_comparison hd hg)
  omega

end

end FunctionFieldComparison
end K
end PadicSections
