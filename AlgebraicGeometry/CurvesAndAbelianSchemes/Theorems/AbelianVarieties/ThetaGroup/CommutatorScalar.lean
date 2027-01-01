import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ScalarOverIdentity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.MulAction
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_act_eq_smul_act_act


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace SchrodingerRepresentation
namespace ThetaActionCommutator

variable {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))

theorem commutator_pt (θ θ' : ThetaPt u.f u.L u.pol t) : (θ * θ' * θ⁻¹ * θ'⁻¹).pt = u.L.one t := by
  have hcomm : ∀ a b : PtGrp u.L t, a * b = b * a := fun a b =>
    show u.L.mul t a b = u.L.mul t b a from u.comm t a b
  have h : ThetaPt.ptHom (θ * θ' * θ⁻¹ * θ'⁻¹) = (1 : PtGrp u.L t) := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm (ThetaPt.ptHom θ) (ThetaPt.ptHom θ'),
      mul_inv_cancel_right, mul_inv_cancel]
  rw [ThetaPt.ptHom_apply] at h
  exact h

end SchrodingerRepresentation.ThetaActionCommutator

open SchrodingerRepresentation.ThetaActionCommutator in
theorem solution
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (θ θ' : ThetaPt u.f u.L u.pol t) :
    ∃ c : Rˣ, ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤),
      θ.act (θ'.act s) = baseScalar u.f t (c : R) • θ'.act (θ.act s) := by
  obtain ⟨c, hc⟩ := PolarisedAbelianScheme.exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one u t
    (θ * θ' * θ⁻¹ * θ'⁻¹) (commutator_pt u t θ θ')
  refine ⟨c, fun s => ?_⟩
  have hgrp : θ * θ' = (θ * θ' * θ⁻¹ * θ'⁻¹) * (θ' * θ) := by group
  rw [← ThetaPt.mul_act, hgrp, ThetaPt.mul_act, hc, ThetaPt.mul_act]
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_act_eq_smul_act_act
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_units_forall_thetaPt_act_act_eq_smul_act_act
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (θ θ' : ThetaPt u.f u.L u.pol t) :
    ∃ c : Rˣ, ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤),
      θ.act (θ'.act s) = baseScalar u.f t (c : R) • θ'.act (θ.act s) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_act_eq_smul_act_act.solution
end
