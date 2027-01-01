import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionBasisPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isSectionBasis_app_pullbackLocalSection_of_isSectionBasis


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace F2Sol

p2m_open "AlgebraicGeometry.Scheme.Modules"

theorem exists_eq_specMap {A R : CommRingCat} (g : Spec A ⟶ Spec R) :
    ∃ θ : R ⟶ A, Spec.map θ = g := by
  refine ⟨(Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso A).hom, ?_⟩
  have h := Scheme.toSpecΓ_naturality g
  rw [← SpecMap_ΓSpecIso_hom, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp] at h
  rw [Spec.map_comp, ← h, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.comp_id]

variable {X : Scheme}

theorem app_bijective_of_iso {M M' : X.Modules} (e : M ≅ M') (U : X.Opens) :
    Function.Bijective (e.hom.app U : Γ(M, U) → Γ(M', U)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨e.inv.app U, fun x => ?_, fun y => ?_⟩
  · change (e.hom.app U ≫ e.inv.app U) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  · change (e.inv.app U ≫ e.hom.app U) y = y
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

theorem app_sum_smul {M M' : X.Modules} (θ : M ⟶ M') (U : X.Opens) {ι : Type*} [Fintype ι]
    (c : ι → Γ(X, U)) (s : ι → Γ(M, U)) :
    θ.app U (∑ j, c j • s j) = ∑ j, c j • θ.app U (s j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => Scheme.Modules.Hom.app_smul θ (c j) (s j)

end F2Sol

theorem solution
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R R' : Type} [CommRing R] [CommRing R'] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R')
    (hr : Spec.map (CommRingCat.ofHom ψ) ≫ t = t')
    (b : pullback u.f t' ⟶ pullback u.f t) (hb₁ : b ≫ pullback.fst u.f t = pullback.fst u.f t')
    (hb₂ : b ≫ pullback.snd u.f t = pullback.snd u.f t' ≫ Spec.map (CommRingCat.ofHom ψ))
    (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) ≅
      (Scheme.Modules.pullback (pullback.fst u.f t')).obj u.pol)
    {m : ℕ} (σ : Fin m → Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤))
    (hσ : Scheme.Modules.IsSectionBasis (pullback.snd u.f t) ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) σ) :
    Scheme.Modules.IsSectionBasis (pullback.snd u.f t') ((Scheme.Modules.pullback (pullback.fst u.f t')).obj u.pol)
      (fun i => c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (σ i) :
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol), ⊤))) := by
  classical
  obtain ⟨θ, hθ⟩ := F2Sol.exists_eq_specMap t
  subst hθ
  subst hr

  let LR : RelativeGroupLaw R (pullback.snd u.f (Spec.map θ)) := RelativeGroupLaw.baseChange (Spec.map θ) u.L
  have hAR : AbelianSchemePropertyBundle R (pullback.snd u.f (Spec.map θ)) :=
    u.bundle.of_isPullback (IsPullback.of_hasPullback u.f (Spec.map θ))
  have hinvR : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map θ))).obj u.pol) :=
    Scheme.Modules.IsInvertible.pullback _ u.pol_isInvertible
  have hvaR : Scheme.Modules.ClosedImmersionBySections ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map θ))).obj u.pol)
      (pullback.snd u.f (Spec.map θ)) :=
    Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback θ.hom (pullback.fst u.f (Spec.map θ))
      (IsPullback.of_hasPullback u.f (Spec.map θ)) u.pol_veryAmple

  have hbPB : IsPullback b (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map θ)) (pullback.snd u.f (Spec.map θ))
      (Spec.map (CommRingCat.ofHom ψ)) := by
    have big : IsPullback (b ≫ pullback.fst u.f (Spec.map θ)) (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map θ))
        u.f (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map θ) := by
      rw [hb₁]; exact IsPullback.of_hasPullback _ _
    exact big.of_right hb₂ (IsPullback.of_hasPullback u.f (Spec.map θ))

  have hc := (GoodReductionJacobian.AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero
    LR hAR _ hinvR hvaR).2.2.1 σ hσ R' ψ _ _ b hbPB

  have hcb := F2Sol.app_bijective_of_iso c ⊤
  show Function.Bijective fun co : Fin m → R' =>
    ∑ i, (((pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map θ)).appLE ⊤ ⊤ le_top).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (co i))) • c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (σ i))
  have key : (fun co : Fin m → R' =>
      ∑ i, (((pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map θ)).appLE ⊤ ⊤ le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (co i))) • c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (σ i))) =
      (fun y => c.hom.app ⊤ y) ∘ (fun co : Fin m → R' =>
        ∑ i, (((pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map θ)).appLE ⊤ (b ⁻¹ᵁ ⊤) le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (co i))) • Scheme.Modules.pullbackLocalSection b (σ i)) := by
    funext co
    exact (F2Sol.app_sum_smul c.hom ⊤ _ _).symm
  rw [key]
  exact hcb.comp hc
end S_AlgebraicGeometry_PolarisedAbelianScheme_isSectionBasis_app_pullbackLocalSection_of_isSectionBasis
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.PolarisedAbelianScheme.isSectionBasis_app_pullbackLocalSection_of_isSectionBasis
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R R' : Type} [CommRing R] [CommRing R'] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R')
    (hr : Spec.map (CommRingCat.ofHom ψ) ≫ t = t')
    (b : pullback u.f t' ⟶ pullback u.f t) (hb₁ : b ≫ pullback.fst u.f t = pullback.fst u.f t')
    (hb₂ : b ≫ pullback.snd u.f t = pullback.snd u.f t' ≫ Spec.map (CommRingCat.ofHom ψ))
    (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) ≅
      (Scheme.Modules.pullback (pullback.fst u.f t')).obj u.pol)
    {m : ℕ} (σ : Fin m → Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤))
    (hσ : Scheme.Modules.IsSectionBasis (pullback.snd u.f t) ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) σ) :
    Scheme.Modules.IsSectionBasis (pullback.snd u.f t') ((Scheme.Modules.pullback (pullback.fst u.f t')).obj u.pol)
      (fun i => c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (σ i) :
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol), ⊤))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isSectionBasis_app_pullbackLocalSection_of_isSectionBasis.solution
end
