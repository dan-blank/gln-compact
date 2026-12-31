import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.PlacesAbove
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.PrincipalIdealNorm
import AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.ConstantResidue

namespace PadicSections
namespace H

open PadicSections.B IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] isDedekindDomain_integralClosure_place₃ LNormE_frac

theorem LNormF_fin : Module.Finite P.1 (integralClosure P.1 F) := IsIntegralClosure.finite P.1 F' F _

theorem isTorsionFree_place_extensionField : Module.IsTorsionFree P.1 F :=
  .of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    refine h.imp (fun h => ?_) id
    rw [IsScalarTower.algebraMap_apply P.1 F' F, map_eq_zero_iff _ (algebraMap F' F).injective] at h
    exact Subtype.ext h

theorem isTorsionFree_place_integralClosure : Module.IsTorsionFree P.1 (integralClosure P.1 F) :=
  have := isTorsionFree_place_extensionField P (F := F)
  IsIntegralClosure.isTorsionFree P.1 F

attribute [local instance] LNormF_fin isTorsionFree_place_integralClosure

end

end H
end PadicSections
