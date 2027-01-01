import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.ExistsPullbackUniverse
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionBasisLocusOpen
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0


universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0.AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme Scheme.Modules.Hom.app IsClosedImmersion Spec.map_id IsClosedImmersion.isStableUnderBaseChange Scheme.Modules.pullbackId Scheme.Modules Scheme.Modules.conjugateEquiv_pullbackId_hom Scheme.ΓSpecIso Scheme.Modules.IsSectionBasisOn FramedPolarisedAbelianScheme FramedPolarisedAbelianScheme.IsPullback PolarisedAbelianScheme Scheme.Modules.ProjPresentation PolarisedAbelianScheme.exists_isPullback_univ Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback"
namespace FramedPolarisedAbelianScheme
p2m_export "AlgebraicGeometry.FramedPolarisedAbelianScheme" "frame_isClosedImmersion frame_basis toPolarisedAbelianScheme frame"
namespace ExistsIsPullbackGlue
p2m_open "AlgebraicGeometry.FramedPolarisedAbelianScheme AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {X : Scheme.{u}}

lemma app_map {M M' : X.Modules} (e : M ⟶ M') {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    e.app V (M.presheaf.map i.op s) = M'.presheaf.map i.op (e.app U s) := by
  have h := e.mapPresheaf.naturality i.op
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, U) → Γ(M', V))) h) s

noncomputable def ofIso {R : Type u} [CommRing R] {f : X ⟶ Spec (.of R)} {M M' : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (e : M ≅ M') : M'.ProjPresentation f N where
  σ i := e.hom.app ⊤ (𝔓.σ i)
  toProj := 𝔓.toProj
  toProj_π := 𝔓.toProj_π
  frame i V hV := by
    have hb := 𝔓.frame i V hV
    have key : (fun g : Γ(X, V) => g • M'.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (e.hom.app ⊤ (𝔓.σ i))) =
        (fun t => e.hom.app V t) ∘
          (fun g : Γ(X, V) => g • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (𝔓.σ i)) := by
      funext g
      simp only [Function.comp_apply, Hom.app_smul, app_map]
    rw [key]
    refine Function.Bijective.comp ?_ hb
    exact ConcreteCategory.bijective_of_isIso (e.hom.app V)
  app_ratio_smul i j := by
    have h := 𝔓.app_ratio_smul i j
    rw [← app_map, ← app_map, ← Hom.app_smul, h]

lemma pullbackId_hom_app_pullbackLocalSection (M : X.Modules) {U : X.Opens} (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackId X).hom.app M).app ((𝟙 X) ⁻¹ᵁ U) (pullbackLocalSection (𝟙 X) s) = s := by
  have h := unit_conjugateEquiv (Adjunction.id (C := X.Modules)) (pullbackPushforwardAdjunction (𝟙 X))
    (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  have h2 := congrArg (fun k => Scheme.Modules.Hom.app k U s) h
  simp only [Functor.id_obj, Adjunction.id_unit, NatTrans.id_app, Scheme.Modules.Hom.comp_app] at h2
  exact h2.symm

lemma isSectionBasisOn_iff_of_bijective {S : Type u} [CommRing S] (f : X ⟶ Spec (CommRingCat.of S))
    {M M' : X.Modules} (θ : M ⟶ M') (V : X.Opens) (hθ : Function.Bijective (θ.app V)) {m : ℕ}
    (σ : Fin m → Γ(M, V)) :
    IsSectionBasisOn f M V σ ↔ IsSectionBasisOn f M' V (fun i => θ.app V (σ i)) := by
  unfold IsSectionBasisOn
  have key : (fun c : Fin m → S =>
      ∑ i, ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • θ.app V (σ i)) =
      (fun t => θ.app V t) ∘ (fun c : Fin m → S =>
        ∑ i, ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • σ i) := by
    funext c
    simp only [Function.comp_apply, map_sum, Hom.app_smul]
  rw [key]
  constructor
  · intro h; exact hθ.comp h
  · intro h
    exact (Function.Bijective.of_comp_iff' hθ _).mp h

lemma isSectionBasisOn_pullback_id {g N n : ℕ} {S : Type u} [CommRing S] (Y : FramedPolarisedAbelianScheme g N n S) :
    IsSectionBasisOn Y.f ((Scheme.Modules.pullback (𝟙 Y.A)).obj Y.pol) ((𝟙 Y.A) ⁻¹ᵁ ⊤)
      (fun i => pullbackLocalSection (𝟙 Y.A) (Y.frame.σ i)) := by
  have hθ : Function.Bijective (((Scheme.Modules.pullbackId Y.A).hom.app Y.pol).app ((𝟙 Y.A) ⁻¹ᵁ ⊤)) :=
    ConcreteCategory.bijective_of_isIso _
  rw [isSectionBasisOn_iff_of_bijective Y.f ((Scheme.Modules.pullbackId Y.A).hom.app Y.pol) _ hθ]
  simp only [pullbackId_hom_app_pullbackLocalSection]
  exact Y.frame_basis

end AlgebraicGeometry.FramedPolarisedAbelianScheme.ExistsIsPullbackGlue

open AlgebraicGeometry.FramedPolarisedAbelianScheme.ExistsIsPullbackGlue AlgebraicGeometry.Scheme.Modules in

theorem solution
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) :
    ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X' := by
  classical
  let : Algebra S S' := φ.toAlgebra

  obtain ⟨u', gA, hg, hmul, hP, ⟨e⟩⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback_univ φ X.toPolarisedAbelianScheme

  have hg' : IsPullback gA u'.f X.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := hg
  obtain ⟨𝔓', hσ', htp, hsq⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback hg' X.frame

  obtain ⟨U, -, hU⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isOpen_forall_isSectionBasisOn_pullback_iff
      X.L X.bundle X.pol X.pol_isInvertible X.pol_veryAmple X.frame.σ
  have hid : IsPullback (𝟙 X.A) X.f X.f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
    have : Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 _ := by
      rw [CommRingCat.ofHom_id]; exact Spec.map_id _
    rw [this]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hUtop : Set.range (PrimeSpectrum.comap (RingHom.id S)) ⊆ U :=
    (hU S (RingHom.id S) X.A X.f (𝟙 X.A) hid).mp (isSectionBasisOn_pullback_id X)
  have hUuniv : U = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro x _
    apply hUtop
    exact ⟨x, by simp [PrimeSpectrum.comap_id]⟩
  have hbasis' : IsSectionBasisOn u'.f ((Scheme.Modules.pullback gA).obj X.pol) (gA ⁻¹ᵁ ⊤)
      (fun i => pullbackLocalSection gA (X.frame.σ i)) :=
    (hU S' φ u'.A u'.f gA hg).mpr (by rw [hUuniv]; exact Set.subset_univ _)

  have hθ : Function.Bijective (e.hom.app (gA ⁻¹ᵁ ⊤)) := ConcreteCategory.bijective_of_isIso _
  have hbasis : IsSectionBasis u'.f u'.pol (ofIso 𝔓' e).σ := by
    have h := (isSectionBasisOn_iff_of_bijective u'.f e.hom (gA ⁻¹ᵁ ⊤) hθ _).mp hbasis'
    have hσ : (ofIso 𝔓' e).σ = fun i => e.hom.app (gA ⁻¹ᵁ ⊤) (pullbackLocalSection gA (X.frame.σ i)) := by
      funext i
      change e.hom.app ⊤ (𝔓'.σ i) = _
      rw [hσ' i]
      rfl
    rw [IsSectionBasis, hσ]
    exact h
  have hci : IsClosedImmersion 𝔓'.toProj :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq X.frame_isClosedImmersion
  refine ⟨{ toPolarisedAbelianScheme := u'
            frame := ofIso 𝔓' e
            frame_isClosedImmersion := hci
            frame_basis := hbasis }, ?_⟩

  exact ⟨gA, hg, hmul, hP, ⟨e⟩, htp⟩
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.FramedPolarisedAbelianScheme

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) :
    ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0.solution
end
