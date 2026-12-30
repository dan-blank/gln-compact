import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.IntegralOfDomainStalks
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_of_field
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem solution {k : Type u} [Field k] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of k)}
    (hJ : AbelianSchemePropertyBundle k f) : IsIntegral J := by
  have := hJ.smooth
  have : LocallyOfFiniteType f := inferInstance
  have : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : IsLocallyNoetherian J := LocallyOfFiniteType.isLocallyNoetherian f
  have : ConnectedSpace J := by
    rw [connectedSpace_iff_univ]
    have hc := hJ.connectedFibres default
    have heq : f.base ⁻¹' {(default : Spec (CommRingCat.of k))} = Set.univ := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rwa [heq] at hc
  exact AlgebraicGeometry.isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk J
    fun x => by
      have := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := f) x
      exact IsRegularLocalRing.isDomain _
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_of_field
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.isIntegral_of_field
    {k : Type u} [Field k] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of k)}
    (hJ : AbelianSchemePropertyBundle k f) : IsIntegral J := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_of_field.solution
end
