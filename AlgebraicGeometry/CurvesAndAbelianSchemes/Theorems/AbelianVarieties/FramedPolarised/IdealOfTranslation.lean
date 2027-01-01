import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IdealOfIdentityPoint
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IdealOfTranslationBySection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_lift_one_comp_translate_comp_fst


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) :
    pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id]) ≫
        Polarisation.translate f L (𝟙 (Spec (CommRingCat.of S))) x ≫ pullback.fst f (𝟙 (Spec (CommRingCat.of S))) = x.1 := by
  have hψ : pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id]) ≫
      (pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ≫ 𝟙 (Spec (CommRingCat.of S))) = 𝟙 (Spec (CommRingCat.of S)) := by
    rw [← Category.assoc, pullback.lift_snd, Category.id_comp]
  unfold Polarisation.translate
  rw [pullback.lift_fst]
  have key := congrArg Subtype.val (L.mul_natural _ _ _ hψ
    ⟨pullback.fst f (𝟙 (Spec (CommRingCat.of S))), pullback.condition⟩
    (GoodReductionJacobian.schemeHomOverComp (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) rfl x))
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at key
  rw [key]
  have h1 : GoodReductionJacobian.schemeHomOverComp
      (pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id])) hψ
      ⟨pullback.fst f (𝟙 (Spec (CommRingCat.of S))), pullback.condition⟩ = L.one (𝟙 (Spec (CommRingCat.of S))) :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, pullback.lift_fst])
  have h2 : GoodReductionJacobian.schemeHomOverComp
      (pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id])) hψ
      (GoodReductionJacobian.schemeHomOverComp (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) rfl x) = x :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, GoodReductionJacobian.schemeHomOverComp_coe,
      ← Category.assoc, pullback.lift_snd, Category.id_comp])
  rw [h1, h2, L.one_mul]
end S_AlgebraicGeometry_Polarisation_lift_one_comp_translate_comp_fst
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.Polarisation.lift_one_comp_translate_comp_fst
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) :
    pullback.lift (L.one (𝟙 (Spec (CommRingCat.of S)))).1 (𝟙 (Spec (CommRingCat.of S))) (by rw [(L.one _).2, Category.comp_id]) ≫
        Polarisation.translate f L (𝟙 (Spec (CommRingCat.of S))) x ≫ pullback.fst f (𝟙 (Spec (CommRingCat.of S))) = x.1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_lift_one_comp_translate_comp_fst.solution
end

namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_of_isPullback_comp


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (X'' : FramedPolarisedAbelianScheme g N n S'')
    (h : FramedPolarisedAbelianScheme.IsPullback (ψ.comp φ) X X'') (h₁ : FramedPolarisedAbelianScheme.IsPullback φ X X') :
    FramedPolarisedAbelianScheme.IsPullback ψ X' X'' := by
  classical
  let a1 : Algebra S S' := φ.toAlgebra
  let a2 : Algebra S' S'' := ψ.toAlgebra
  let a3 : Algebra S S'' := (ψ.comp φ).toAlgebra
  have : IsScalarTower S S' S'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨gA'', hg'', hhom'', hP'', ⟨pol''⟩, hι''⟩ := h
  obtain ⟨gA', hg', hhom', hP', ⟨pol'⟩, hι'⟩ := h₁
  have hSpec : Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]

  obtain ⟨gA, hgA, hgf⟩ : ∃ gA : X''.A ⟶ X'.A, gA ≫ gA' = gA'' ∧ gA ≫ X'.f = X''.f ≫ Spec.map (CommRingCat.ofHom ψ) :=
    ⟨hg'.lift gA'' (X''.f ≫ Spec.map (CommRingCat.ofHom ψ)) (by rw [hg''.w, hSpec, Category.assoc]),
      hg'.lift_fst _ _ _, hg'.lift_snd _ _ _⟩
  subst hgA
  have hg : CategoryTheory.IsPullback gA X''.f X'.f (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right ?_ hgf hg'
    rw [← hSpec]; exact hg''
  refine ⟨gA, hg, ?_, ?_, ⟨?_⟩, ?_⟩
  ·
    intro T₀ t x y
    apply hg'.hom_ext
    · rw [Category.assoc, hhom'' t x y, hhom' _ _ _]
      have hψ1 : 𝟙 T₀ ≫ ((t ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) =
          t ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
        rw [Category.id_comp, hSpec, Category.assoc]
      have key := fun (a b : SchemeHomOver ((t ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) X.f) =>
        congrArg Subtype.val (X.L.mul_natural _ _ (𝟙 T₀) hψ1 a b)
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp] at key
      rw [key]
      congr 2
    · rw [Category.assoc, hgf, ← Category.assoc, (X''.L.mul t x y).2]
      exact ((X'.L.mul _ _ _).2).symm
  ·
    intro i
    apply hg'.hom_ext
    · rw [Category.assoc, hP'' i, Category.assoc, hP' i, ← Category.assoc, ← hSpec]
    · rw [Category.assoc, hgf, ← Category.assoc, (X''.P i).2, Category.assoc, (X'.P i).2, Category.id_comp, Category.comp_id]
  ·
    exact (Scheme.Modules.pullback gA).mapIso pol'.symm ≪≫ (Scheme.Modules.pullbackComp gA gA').app X.pol ≪≫ pol''
  ·
    have hPB := AlgebraicGeometry.ProjSpace.isPullback_map S S' N
    have hPB' := AlgebraicGeometry.ProjSpace.isPullback_map S' S'' N

    have hmaps : ProjSpace.map S' S'' N ≫ ProjSpace.map S S' N = ProjSpace.map S S'' N := by
      have := (AlgebraicGeometry.ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower S' S''
        (𝟙 _) (𝟙 _) (𝟙 _) (ProjSpace.map S S' N) (ProjSpace.map S' S'' N)
        (by simpa using hPB) (by simp) (by simpa using hPB') (by simp)).2
      simpa using this
    apply hPB.hom_ext
    · show (X''.frame.toProj ≫ ProjSpace.map S' S'' N) ≫ ProjSpace.map S S' N = (gA ≫ X'.frame.toProj) ≫ ProjSpace.map S S' N
      rw [Category.assoc, hmaps, hι'']
      simp only [Category.assoc]
      rw [hι']
    · rw [Category.assoc, hPB'.w, ← Category.assoc, X''.frame.toProj_π, Category.assoc, X'.frame.toProj_π, hgf]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_of_isPullback_comp
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_of_isPullback_comp
    {g N n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (X'' : FramedPolarisedAbelianScheme g N n S'')
    (h : FramedPolarisedAbelianScheme.IsPullback (ψ.comp φ) X X'') (h₁ : FramedPolarisedAbelianScheme.IsPullback φ X X') :
    FramedPolarisedAbelianScheme.IsPullback ψ X' X'' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_of_isPullback_comp.solution
end

namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_exists_translate_comp_eq_iff_map_eq_bot


attribute [local instance] MvPolynomial.gradedAlgebra

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp_coe GoodReductionJacobian AlgebraicGeometry.Polarisation"
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hU : IsUnit U) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T) (Y : FramedPolarisedAbelianScheme g N n T),
      FramedPolarisedAbelianScheme.IsPullback φ X Y →
      ∀ (P' : Scheme.Modules.ProjPresentation Y.pol Y.f N),
        (∀ i : Fin (N + 1), P'.σ i =
          ∑ j : Fin (N + 1), ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ (U i j)))) • Y.frame.σ j) →
        ((∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) Y.f,
            Polarisation.translate Y.f Y.L (𝟙 (Spec (CommRingCat.of T))) x ≫ pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫
                Y.frame.toProj =
              pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫ P'.toProj) ↔
          J.map φ = ⊥) := by
  classical
  obtain ⟨Jpt, hJptfg, hpt⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_exists_comp_toProj_eq_one_comp_iff_map_eq_bot X U hU

  let φ₁ : S →+* S ⧸ Jpt := Ideal.Quotient.mk Jpt
  obtain ⟨X₁, hX₁⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback φ₁ X
  have hU₁ : IsUnit (U.map φ₁) := hU.map φ₁.mapMatrix
  obtain ⟨X₁', P₁, -, -, -, hP₁σ⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame X₁ (U.map φ₁) hU₁
  have hJpt₁ : Jpt.map φ₁ = ⊥ := Ideal.map_quotient_self Jpt
  obtain ⟨x₀, hx₀⟩ := (hpt (S ⧸ Jpt) φ₁ X₁ hX₁ P₁ hP₁σ).mpr hJpt₁
  obtain ⟨Jeq, hJeqfg, heq⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_translate_comp_eq_iff_map_eq_bot_of_section
      X₁ (U.map φ₁) hU₁ x₀

  obtain ⟨s, hs⟩ := hJeqfg
  obtain ⟨lift, hlift⟩ : ∃ lift : S ⧸ Jpt → S, ∀ a, φ₁ (lift a) = a :=
    ⟨fun a => (Ideal.Quotient.mk_surjective a).choose, fun a => (Ideal.Quotient.mk_surjective a).choose_spec⟩
  let J₂ : Ideal S := Ideal.span ((s.image lift : Finset S) : Set S)
  have hJ₂ : J₂.map φ₁ = Jeq := by
    rw [Ideal.map_span, ← hs]
    congr 1
    ext a
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and, hlift, exists_eq_right]
  refine ⟨Jpt ⊔ J₂, Submodule.FG.sup hJptfg ⟨s.image lift, rfl⟩, ?_⟩

  have factor : ∀ {T : Type} [CommRing T] (φ : S →+* T), Jpt.map φ = ⊥ →
      ∃ φbar : S ⧸ Jpt →+* T, φbar.comp φ₁ = φ := by
    intro T _ φ hφ
    refine ⟨Ideal.Quotient.lift Jpt φ fun a ha => ?_, RingHom.ext fun a => by simp [φ₁]⟩
    have : φ a ∈ Jpt.map φ := Ideal.mem_map_of_mem φ ha
    rwa [hφ, Ideal.mem_bot] at this
  have hJmap : ∀ {T : Type} [CommRing T] (φbar : S ⧸ Jpt →+* T),
      (Jpt ⊔ J₂).map (φbar.comp φ₁) = Jeq.map φbar := by
    intro T _ φbar
    rw [← Ideal.map_map, Ideal.map_sup, hJpt₁, hJ₂, bot_sup_eq]

  have one_gA : ∀ {T : Type} [CommRing T] (ψ : S ⧸ Jpt →+* T) {Z : FramedPolarisedAbelianScheme g N n T}
      (γ : Z.A ⟶ X₁.A) (hγ : CategoryTheory.IsPullback γ Z.f X₁.f (Spec.map (CommRingCat.ofHom ψ)))
      (hγhom : ∀ {T' : Scheme.{0}} (t' : T' ⟶ Spec (CommRingCat.of T)) (x y : SchemeHomOver t' Z.f),
        (Z.L.mul t' x y).1 ≫ γ =
          (X₁.L.mul (t' ≫ Spec.map (CommRingCat.ofHom ψ))
            ⟨x.1 ≫ γ, by rw [Category.assoc, hγ.w, ← Category.assoc, x.2]⟩
            ⟨y.1 ≫ γ, by rw [Category.assoc, hγ.w, ← Category.assoc, y.2]⟩).1),
      (Z.L.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ γ = Spec.map (CommRingCat.ofHom ψ) ≫ (X₁.L.one (𝟙 (Spec (CommRingCat.of (S ⧸ Jpt))))).1 := by
    intro T _ ψ Z γ hγ hγhom
    let : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of T)) ≫ Spec.map (CommRingCat.ofHom ψ)) X₁.f) := X₁.L.pointGroup _
    have h11 := hγhom (𝟙 _) (Z.L.one _) (Z.L.one _)
    rw [Z.L.one_mul] at h11
    let a : SchemeHomOver (𝟙 (Spec (CommRingCat.of T)) ≫ Spec.map (CommRingCat.ofHom ψ)) X₁.f :=
      ⟨(Z.L.one (𝟙 _)).1 ≫ γ, by rw [Category.assoc, hγ.w, ← Category.assoc, (Z.L.one (𝟙 _)).2]⟩
    have h11' : a * a = a * 1 := by rw [mul_one]; exact (Subtype.ext h11).symm
    have h1 : (Z.L.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ γ =
        (X₁.L.one (𝟙 (Spec (CommRingCat.of T)) ≫ Spec.map (CommRingCat.ofHom ψ))).1 := congrArg Subtype.val (mul_left_cancel h11')
    have h2 := congrArg Subtype.val (X₁.L.one_natural (𝟙 (Spec (CommRingCat.of (S ⧸ Jpt)))) (𝟙 (Spec (CommRingCat.of T)) ≫ Spec.map (CommRingCat.ofHom ψ))
      (Spec.map (CommRingCat.ofHom ψ)) (by simp))
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
    rw [h1, ← h2]

  have pin : ∀ {T : Type} [CommRing T] (ψ : S ⧸ Jpt →+* T) (Y : FramedPolarisedAbelianScheme g N n T)
      (hY₁ : FramedPolarisedAbelianScheme.IsPullback ψ X₁ Y) (P' : Scheme.Modules.ProjPresentation Y.pol Y.f N)
      (hP'σ : ∀ i : Fin (N + 1), P'.σ i =
        ∑ j : Fin (N + 1), ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (ψ ((U.map φ₁) i j)))) • Y.frame.σ j)
      (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) Y.f)
      (hx : x.1 ≫ Y.frame.toProj = (Y.L.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ P'.toProj),
      (letI : Algebra (S ⧸ Jpt) T := ψ.toAlgebra;
        x.1 ≫ Y.frame.toProj ≫ ProjSpace.map (S ⧸ Jpt) T N = Spec.map (CommRingCat.ofHom ψ) ≫ x₀.1 ≫ X₁.frame.toProj) := by
    intro T _ ψ Y hY₁ P' hP'σ x hx
    let : Algebra (S ⧸ Jpt) T := ψ.toAlgebra
    obtain ⟨gA, hg, hhom, -, -, hι⟩ := hY₁
    have hUT : IsUnit ((U.map φ₁).map (algebraMap (S ⧸ Jpt) T)) := hU₁.map (algebraMap (S ⧸ Jpt) T).mapMatrix

    have hP' : P'.toProj = Y.frame.toProj ≫ ProjSpace.linMap T N ((U.map φ₁).map (algebraMap (S ⧸ Jpt) T)) hUT :=
      AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_comp_linMap_of_sigma_eq_sum_smul Y.frame P' _ hUT
        (fun i => by rw [hP'σ i]; rfl)
    have hP₁ : P₁.toProj = X₁.frame.toProj ≫ ProjSpace.linMap (S ⧸ Jpt) N (U.map φ₁) hU₁ :=
      AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_comp_linMap_of_sigma_eq_sum_smul X₁.frame P₁ _ hU₁ hP₁σ
    rw [← Category.assoc, hx, Category.assoc, hP', Category.assoc, AlgebraicGeometry.ProjSpace.linMap_map_comp_map N (U.map φ₁) hU₁ hUT,
      ← Category.assoc Y.frame.toProj, hι, Category.assoc, ← hP₁, ← Category.assoc, one_gA ψ gA hg hhom, Category.assoc, hx₀]

  intro T _ φ Y hY P' hP'σ
  have forced : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) Y.f,
      Polarisation.translate Y.f Y.L (𝟙 (Spec (CommRingCat.of T))) x ≫ pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫
          Y.frame.toProj = pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫ P'.toProj →
      x.1 ≫ Y.frame.toProj = (Y.L.one (𝟙 (Spec (CommRingCat.of T)))).1 ≫ P'.toProj := by
    intro x hx
    rw [← AlgebraicGeometry.Polarisation.lift_one_comp_translate_comp_fst Y.f Y.L x, Category.assoc, Category.assoc, hx,
      ← Category.assoc, pullback.lift_fst]
  have reindex : ∀ (φbar : S ⧸ Jpt →+* T), φbar.comp φ₁ = φ → ∀ i : Fin (N + 1), P'.σ i =
      ∑ j : Fin (N + 1), ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φbar ((U.map φ₁) i j)))) •
        Y.frame.σ j := by
    intro φbar hφ i
    rw [hP'σ i]
    simp only [Matrix.map_apply, ← hφ, RingHom.comp_apply]
  constructor
  · rintro ⟨x, hx⟩
    have hJφ : Jpt.map φ = ⊥ := (hpt T φ Y hY P' hP'σ).mp ⟨x, forced x hx⟩
    obtain ⟨φbar, hφ⟩ := factor φ hJφ
    subst hφ
    have hY₁ := AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_of_isPullback_comp φ₁ φbar X X₁ Y hY hX₁
    rw [hJmap]
    exact (heq T φbar Y hY₁ P' (reindex φbar rfl) x (pin φbar Y hY₁ P' (reindex φbar rfl) x (forced x hx))).mp hx
  · intro hJ
    have hJφ : Jpt.map φ = ⊥ := by
      apply le_bot_iff.mp
      calc Jpt.map φ ≤ (Jpt ⊔ J₂).map φ := Ideal.map_mono le_sup_left
        _ = ⊥ := hJ
    obtain ⟨φbar, hφ⟩ := factor φ hJφ
    subst hφ
    have hY₁ := AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_of_isPullback_comp φ₁ φbar X X₁ Y hY hX₁
    obtain ⟨x, hxf⟩ := (hpt T (φbar.comp φ₁) Y hY P' hP'σ).mpr hJφ
    rw [hJmap] at hJ
    exact ⟨x, (heq T φbar Y hY₁ P' (reindex φbar rfl) x (pin φbar Y hY₁ P' (reindex φbar rfl) x hxf)).mpr hJ⟩
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_exists_translate_comp_eq_iff_map_eq_bot
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_exists_translate_comp_eq_iff_map_eq_bot
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hU : IsUnit U) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T) (Y : FramedPolarisedAbelianScheme g N n T),
      FramedPolarisedAbelianScheme.IsPullback φ X Y →
      ∀ (P' : Scheme.Modules.ProjPresentation Y.pol Y.f N),
        (∀ i : Fin (N + 1), P'.σ i =
          ∑ j : Fin (N + 1), ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ (U i j)))) • Y.frame.σ j) →
        ((∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) Y.f,
            Polarisation.translate Y.f Y.L (𝟙 (Spec (CommRingCat.of T))) x ≫ pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫
                Y.frame.toProj =
              pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫ P'.toProj) ↔
          J.map φ = ⊥) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_exists_translate_comp_eq_iff_map_eq_bot.solution
end
