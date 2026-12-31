import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.IntegralClosurePrimes

namespace PadicSections
namespace H

open PadicSections.B IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

theorem isDedekindDomain_integralClosure_place₃ : IsDedekindDomain (integralClosure P.1 F) :=
  IsIntegralClosure.isDedekindDomain P.1 F' F _

theorem LNormE_frac : IsFractionRing (integralClosure P.1 F) F :=
  IsIntegralClosure.isFractionRing_of_finite_extension P.1 F' F _

attribute [local instance] isDedekindDomain_integralClosure_place₃ LNormE_frac

end

end H
end PadicSections
