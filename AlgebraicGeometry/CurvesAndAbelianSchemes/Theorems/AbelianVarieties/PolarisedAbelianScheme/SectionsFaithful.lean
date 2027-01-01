import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ExistsFrame
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfPullback
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_eq_zero_of_forall_baseScalar_smul_eq_zero


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_eq_zero_of_forall_baseScalar_smul_eq_zero.AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TopologicalSpace Opposite"

open scoped BigOperators

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_preimage Scheme.Modules.pullback Spec Spec.map Scheme Spec.preimage Scheme.Modules Scheme.Modules.map_smul PolarisedAbelianScheme Scheme.Modules.ProjPresentation Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq"
namespace PolarisedAbelianScheme
p2m_export "AlgebraicGeometry.PolarisedAbelianScheme" "IsPullback pol_veryAmple bundle f pol"
namespace FaithfulSections
p2m_open "AlgebraicGeometry.PolarisedAbelianScheme AlgebraicGeometry"

variable {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))

theorem main (a : R)
    (h : ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤), baseScalar u.f t a • s = 0) : a = 0 := by
  obtain ⟨N, 𝔓, -⟩ := u.pol_veryAmple
  obtain ⟨𝔓', -, -⟩ :=
    Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq (pullback.fst u.f t) 𝔓
  have key : ∀ x : ↥(pullback u.f t), ∃ U : (pullback u.f t).Opens, x ∈ U ∧
      (pullback u.f t).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (baseScalar u.f t a) = 0 := by
    intro x
    obtain ⟨i, U, hxU, hfr⟩ := 𝔓'.exists_mem_isFrameOn x
    refine ⟨U, hxU, ?_⟩
    apply (hfr.smul_eq_zero_iff le_top le_rfl _).1
    rw [← Scheme.Modules.map_smul, h (𝔓'.σ i), map_zero]
  choose U hxU hU using key
  have hcover : (⊤ : (pullback u.f t).Opens) ≤ ⨆ x, U x := fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩
  have hv : baseScalar u.f t a = 0 :=
    (pullback u.f t).sheaf.eq_of_locally_eq' U ⊤ (fun x => homOfLE le_top) hcover (baseScalar u.f t a) 0
      (fun x => by rw [map_zero]; exact hU x)
  have hP : CategoryTheory.IsPullback (pullback.fst u.f t) (pullback.snd u.f t) u.f
      (Spec.map (CommRingCat.ofHom (Spec.preimage t).hom)) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    exact CategoryTheory.IsPullback.of_hasPullback u.f t
  have bij := u.bundle.bijective_specIso_inv_comp_appTop_of_isPullback (Spec.preimage t).hom
    (pullback.snd u.f t) (pullback.fst u.f t) hP
  apply bij.1
  change baseScalar u.f t a = baseScalar u.f t 0
  rw [hv]
  change (0 : Γ(pullback u.f t, ⊤)) = baseScalarHom u.f t 0
  rw [map_zero]

end AlgebraicGeometry.PolarisedAbelianScheme.FaithfulSections

theorem solution
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (a : R)
    (h : ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤), baseScalar u.f t a • s = 0) :
    a = 0 :=
  AlgebraicGeometry.PolarisedAbelianScheme.FaithfulSections.main u t a h

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_eq_zero_of_forall_baseScalar_smul_eq_zero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.PolarisedAbelianScheme.eq_zero_of_forall_baseScalar_smul_eq_zero
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (a : R)
    (h : ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤), baseScalar u.f t a • s = 0) :
    a = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_eq_zero_of_forall_baseScalar_smul_eq_zero.solution
end
