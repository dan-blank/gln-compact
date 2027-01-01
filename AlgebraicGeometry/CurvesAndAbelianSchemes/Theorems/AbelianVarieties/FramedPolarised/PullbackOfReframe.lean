import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.ChangeOfFrame
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.LevelGroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.RestrictScalars
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.UniqueUpToUnit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.RescaleSections
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_of_isPullback_of_isReframe


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace CL5_29

noncomputable def copyBase {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {f f' : X ⟶ Spec (.of R)} {N : ℕ}
    (h : f = f') (P : M.ProjPresentation f N) : M.ProjPresentation f' N :=
  ⟨P.σ, P.toProj, P.toProj_π.trans h, P.frame, P.app_ratio_smul⟩

@[scoped simp] theorem copyBase_σ {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {f f' : X ⟶ Spec (.of R)} {N : ℕ}
    (h : f = f') (P : M.ProjPresentation f N) (i : Fin (N + 1)) : (copyBase h P).σ i = P.σ i := rfl

@[scoped simp] theorem copyBase_toProj {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {f f' : X ⟶ Spec (.of R)} {N : ℕ}
    (h : f = f') (P : M.ProjPresentation f N) : (copyBase h P).toProj = P.toProj := rfl

end CL5_29
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_of_isPullback_of_isReframe.CL5_29"

open CL5_29 in
theorem solution
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (X X' : FramedPolarisedAbelianScheme g N n S) (Y Y' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X Y) (hX : X.IsChangeOfFrame U X') (hY : Y.IsChangeOfFrame (U.map φ) Y') :
    FramedPolarisedAbelianScheme.IsPullback φ X' Y' := by
  classical
  obtain ⟨P', hP'ci, hP'b, rfl, hσP⟩ := hX
  obtain ⟨Q', hQ'ci, hQ'b, rfl, hσQ⟩ := hY
  obtain ⟨gA, hg, hlaw, hPt, polarization_condition, hfr⟩ := h
  refine ⟨gA, hg, hlaw, hPt, polarization_condition, ?_⟩
  let : Algebra S S' := φ.toAlgebra

  obtain ⟨PX, hPXσ, hPXt⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq gA X.frame
  obtain ⟨PX', hPX'σ, hPX't⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq gA P'

  obtain ⟨e⟩ := polarization_condition
  obtain ⟨PY, hPYt, hPYσ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso PX e
  obtain ⟨PY', hPY't, hPY'σ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso PX' e

  obtain ⟨QY, hQYσ, hQYt⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_sigma_eq_toProj_eq_comp_map_of_algebraMap (R := S) (A := S') Y.frame
  obtain ⟨QY', hQY'σ, hQY't⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_sigma_eq_toProj_eq_comp_map_of_algebraMap (R := S) (A := S') Q'
  have hbase : gA ≫ X.f = Y.f ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := hg.w

  have htp : QY.toProj = (copyBase hbase PY).toProj := by
    rw [copyBase_toProj, hPYt, hPXt, hQYt]; exact hfr
  obtain ⟨u, hu⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_unit_smul_eq_of_toProj_eq QY (copyBase hbase PY) htp

  have hsc : ∀ i j : Fin (N + 1),
      gA.app ⊤ ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (U i j))) =
        (Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S')).inv.hom ((U.map φ) i j)) := by
    intro i j
    have e1 : X.f.appLE ⊤ ⊤ le_top = X.f.appTop := (Scheme.Hom.app_eq_appLE X.f).symm
    have e2 : Y.f.appLE ⊤ ⊤ le_top = Y.f.appTop := (Scheme.Hom.app_eq_appLE Y.f).symm
    rw [e1, e2, Matrix.map_apply]
    have h1 : (X.f.appTop ≫ gA.appTop) = (Spec.map (CommRingCat.ofHom φ)).appTop ≫ Y.f.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hg.w]
    have h2 := congrArg (fun k => k.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (U i j))) h1
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    have h3 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
    have h4 := congrArg (fun k => k.hom (U i j)) h3
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h4
    exact h2.trans (congrArg _ h4.symm)

  have hu' : ∀ i, (copyBase hbase PY').σ i = (u : Γ(Y.A, ⊤)) • QY'.σ i := by
    intro i
    have huj : ∀ j, (ConcreteCategory.hom (Scheme.Modules.Hom.app e.hom (gA ⁻¹ᵁ ⊤)))
        (Scheme.Modules.pullbackLocalSection gA (X.frame.σ j)) = (u : Γ(Y.A, ⊤)) • Y.frame.σ j := fun j => by
      have := hu j
      rw [copyBase_σ, hPYσ, hPXσ, hQYσ] at this
      exact this
    rw [copyBase_σ, hPY'σ, hPX'σ, hQY'σ, hσQ, hσP]
    show (ConcreteCategory.hom (Scheme.Modules.Hom.app e.hom (gA ⁻¹ᵁ ⊤)))
        (Scheme.Modules.pullbackLocalSection gA
          (∑ j, (X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (U i j)) • X.frame.σ j)) = _
    rw [Scheme.Modules.pullbackLocalSection_sum, map_sum (ConcreteCategory.hom (Scheme.Modules.Hom.app e.hom (gA ⁻¹ᵁ ⊤))),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul, huj j, ← hsc i j]
    set c : Γ(Y.A, ⊤) := (gA.app ⊤) ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (U i j))) with hc
    show c • ((u : Γ(Y.A, ⊤)) • Y.frame.σ j) = (u : Γ(Y.A, ⊤)) • (c • Y.frame.σ j)
    rw [smul_smul, smul_smul, mul_comm]
  have key := AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_of_sigma_eq_smul QY' (copyBase hbase PY')
    (u : Γ(Y.A, ⊤)) u.isUnit hu'
  rw [copyBase_toProj, hPY't, hPX't, hQY't] at key
  exact key.symm
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_of_isPullback_of_isReframe
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_of_isPullback_of_isChangeOfFrame
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (X X' : FramedPolarisedAbelianScheme g N n S) (Y Y' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X Y) (hX : X.IsChangeOfFrame U X') (hY : Y.IsChangeOfFrame (U.map φ) Y') :
    FramedPolarisedAbelianScheme.IsPullback φ X' Y' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_of_isPullback_of_isReframe.solution
end
