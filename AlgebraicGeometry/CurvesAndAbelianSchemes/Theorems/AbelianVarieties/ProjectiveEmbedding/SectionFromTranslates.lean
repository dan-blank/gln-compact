import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.TheoremOfTheSquare
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.VanishingIffSupportMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealTensorProduct
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.ZeroSchemeIdealIsoMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.FrameOffSupportMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsoOfFramesMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPowerMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.CommutativeRings.TrivialSquareZeroExtensionLocal
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one

set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped CategoryTheory.MonObj

namespace ProductOfTranslatedSections

section generic

variable {X : Scheme.{u}}

theorem comp_iso_eq_zero_iff {C : Type*} [Category C] [Preadditive C] {P Q R : C} (f : P ⟶ Q) (e : Q ⟶ R) [IsIso e] :
    f ≫ e = 0 ↔ f = 0 := Preadditive.IsIso.comp_right_eq_zero f e

theorem iso_comp_eq_zero_iff {C : Type*} [Category C] [Preadditive C] {P Q R : C} (e : P ⟶ Q) (f : Q ⟶ R) [IsIso e] :
    e ≫ f = 0 ↔ f = 0 := Preadditive.IsIso.comp_left_eq_zero e f

theorem pullbackSection_comp {X' : Scheme.{u}} (F : X' ⟶ X) {M M' : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (φ : M ⟶ M') :
    Scheme.Modules.pullbackSection F (s ≫ φ) =
      Scheme.Modules.pullbackSection F s ≫ (Scheme.Modules.pullback F).map φ := by
  simp [Scheme.Modules.pullbackSection, Functor.map_comp]

theorem pullbackSection_comp_eq_zero_iff {X' : Scheme.{u}} (F : X' ⟶ X) {M M' : X.Modules} (s : 𝟙_ X.Modules ⟶ M)
    (φ : M ⟶ M') [IsIso φ] :
    Scheme.Modules.pullbackSection F (s ≫ φ) = 0 ↔ Scheme.Modules.pullbackSection F s = 0 := by
  rw [pullbackSection_comp]
  exact comp_iso_eq_zero_iff _ _

theorem pullbackSection_eq_zero_iff_map_eq_zero {X' : Scheme.{u}} (F : X' ⟶ X) {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) :
    Scheme.Modules.pullbackSection F s = 0 ↔ (Scheme.Modules.pullback F).map s = 0 := by
  rw [Scheme.Modules.pullbackSection_def]
  exact iso_comp_eq_zero_iff _ _

theorem pullbackSection_pullbackSection_eq_zero_iff {X' X'' : Scheme.{u}} (G : X'' ⟶ X') (F : X' ⟶ X) {M : X.Modules}
    (s : 𝟙_ X.Modules ⟶ M) :
    Scheme.Modules.pullbackSection G (Scheme.Modules.pullbackSection F s) = 0 ↔
      Scheme.Modules.pullbackSection (G ≫ F) s = 0 := by
  rw [pullbackSection_eq_zero_iff_map_eq_zero, pullbackSection_eq_zero_iff_map_eq_zero (G ≫ F),
    Scheme.Modules.pullbackSection_def]
  have hmc : (Scheme.Modules.pullback G).map ((Scheme.Modules.pullbackUnitIso F).inv ≫ (Scheme.Modules.pullback F).map s) =
      (Scheme.Modules.pullback G).map (Scheme.Modules.pullbackUnitIso F).inv ≫
        (Scheme.Modules.pullback G).map ((Scheme.Modules.pullback F).map s) := Functor.map_comp _ _ _
  rw [hmc, iso_comp_eq_zero_iff]
  have h := (Scheme.Modules.pullbackComp G F).hom.naturality s
  have h' : (Scheme.Modules.pullback G).map ((Scheme.Modules.pullback F).map s) =
      ((Scheme.Modules.pullbackComp G F).hom.app _ ≫ (Scheme.Modules.pullback (G ≫ F)).map s) ≫
        (Scheme.Modules.pullbackComp G F).inv.app M := by
    rw [← h]
    simp [Functor.comp_map]
  rw [h', comp_iso_eq_zero_iff, iso_comp_eq_zero_iff]

theorem hom_ne_zero_of_isIso [Nonempty X] {M : X.Modules} (e : 𝟙_ X.Modules ⟶ M) [IsIso e] : e ≠ 0 := by
  intro h
  have key : ∀ g : M ⟶ 𝟙_ X.Modules, e ≫ g = 𝟙 _ → (𝟙 (𝟙_ X.Modules)) = 0 := fun g hg => by
    rw [← hg, h, Limits.zero_comp]
  have h1 : (𝟙 (𝟙_ X.Modules)) = 0 := key (inv e) (IsIso.hom_inv_id e)
  have h2 := congrArg (fun φ : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules => Scheme.Modules.ofUnitSection ⊤ (φ.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1))) h1
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h2

  have h3 : (1 : Γ(X, ⊤)) = 0 := h2
  obtain ⟨x⟩ := ‹Nonempty X›
  have := congrArg (fun r => X.presheaf.germ ⊤ x trivial r) h3
  simp at this

theorem support_zeroSchemeIdeal_eq_empty_of_isIso {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) [IsIso s] : ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hz := (hM.pullbackSection_eq_zero_iff_mem_support_monoidalV2 s (X.fromSpecResidueField x)).mpr
    (by
      rw [← SetLike.mem_coe]
      convert hx using 2
      exact Scheme.fromSpecResidueField_apply x _)
  rw [Scheme.Modules.pullbackSection_def] at hz
  have : IsIso ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map s) := Functor.map_isIso _ _
  have : IsIso ((Scheme.Modules.pullbackUnitIso (X.fromSpecResidueField x)).inv ≫
      (Scheme.Modules.pullback (X.fromSpecResidueField x)).map s) := IsIso.comp_isIso
  exact hom_ne_zero_of_isIso _ hz

theorem support_zeroSchemeIdeal_pullbackSection {X' : Scheme.{u}} (F : X' ⟶ X) {M : X.Modules}
    (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) :
    ((Scheme.Modules.zeroSchemeIdeal (Scheme.Modules.pullbackSection F s)).support : Set X') =
      F.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) := by
  rw [← hM.comap_zeroSchemeIdeal_monoidalV2 F s, Scheme.IdealSheafData.support_comap]
  rfl

theorem support_zeroSchemeIdeal_tensor {M N : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N) (σ : 𝟙_ X.Modules ⟶ M) (τ : 𝟙_ X.Modules ⟶ N) :
    ((Scheme.Modules.zeroSchemeIdeal ((λ_ (𝟙_ X.Modules)).inv ≫ (σ ⊗ₘ τ))).support : Set X) =
      ((Scheme.Modules.zeroSchemeIdeal σ).support : Set X) ∪ ((Scheme.Modules.zeroSchemeIdeal τ).support : Set X) := by
  rw [hM.zeroSchemeIdeal_tensorHom_monoidalV2 hN, Scheme.IdealSheafData.support_mul]
  simp only [TopologicalSpace.Closeds.coe_sup]

theorem tensorHom_eq_zero_iff_left {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    {M N : C} (σ : 𝟙_ C ⟶ M) (τ : 𝟙_ C ⟶ N) [IsIso τ] : (σ ⊗ₘ τ) = 0 ↔ σ = 0 := by
  rw [MonoidalCategory.tensorHom_def, comp_iso_eq_zero_iff, MonoidalCategory.whiskerRight_id, iso_comp_eq_zero_iff,
    comp_iso_eq_zero_iff]

theorem tensorHom_eq_zero_iff_right {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    {M N : C} (σ : 𝟙_ C ⟶ M) (τ : 𝟙_ C ⟶ N) [IsIso σ] : (σ ⊗ₘ τ) = 0 ↔ τ = 0 := by
  rw [MonoidalCategory.tensorHom_def', comp_iso_eq_zero_iff, MonoidalCategory.id_whiskerLeft, iso_comp_eq_zero_iff,
    comp_iso_eq_zero_iff]

theorem pullbackSection_tensor_eq_zero_iff {X' : Scheme.{u}} (F : X' ⟶ X) {M N : X.Modules}
    (σ : 𝟙_ X.Modules ⟶ M) (τ : 𝟙_ X.Modules ⟶ N) :
    Scheme.Modules.pullbackSection F ((λ_ (𝟙_ X.Modules)).inv ≫ (σ ⊗ₘ τ)) = 0 ↔
      (Scheme.Modules.pullbackSection F σ ⊗ₘ Scheme.Modules.pullbackSection F τ) = 0 := by
  rw [pullbackSection_eq_zero_iff_map_eq_zero, Functor.map_comp, iso_comp_eq_zero_iff, Functor.Monoidal.map_tensor,
    iso_comp_eq_zero_iff, comp_iso_eq_zero_iff]
  have hσ : (Scheme.Modules.pullback F).map σ =
      (Scheme.Modules.pullbackUnitIso F).hom ≫ Scheme.Modules.pullbackSection F σ := by
    simp [Scheme.Modules.pullbackSection]
  have hτ : (Scheme.Modules.pullback F).map τ =
      (Scheme.Modules.pullbackUnitIso F).hom ≫ Scheme.Modules.pullbackSection F τ := by
    simp [Scheme.Modules.pullbackSection]
  rw [hσ, hτ, ← MonoidalCategory.tensorHom_comp_tensorHom, iso_comp_eq_zero_iff]

end generic

section dualNumber

variable (k : Type u) [Field k]

noncomputable abbrev oPt : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (DualNumber k)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)

scoped instance instIsLocalRingDualNumber : IsLocalRing (DualNumber k) := TrivSqZeroExt.isLocalRing

scoped instance instIsLocalHomCarrierOfTrivSqZeroExtRingHomHomOfHomFstHom : IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom).hom :=
  ⟨fun a ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simpa using ha)⟩

theorem oPt_base_closedPoint :
    (oPt k).base (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint (DualNumber k) :=
  Spec_closedPoint

variable {k}

theorem isIso_of_pullbackSection_oPt_ne_zero {N : (Spec (CommRingCat.of (DualNumber k))).Modules}
    (hN : Scheme.Modules.IsInvertible N) (τ : 𝟙_ _ ⟶ N) (hτ : Scheme.Modules.pullbackSection (oPt k) τ ≠ 0) :
    IsIso τ := by
  have hnot : IsLocalRing.closedPoint (DualNumber k) ∉
      ((Scheme.Modules.zeroSchemeIdeal τ).support : Set (Spec (CommRingCat.of (DualNumber k)))) := by
    rw [← oPt_base_closedPoint k]
    exact fun h => hτ ((hN.pullbackSection_eq_zero_iff_mem_support_monoidalV2 τ (oPt k)).mpr h)
  have hsupp : ((Scheme.Modules.zeroSchemeIdeal τ).support : Set (Spec (CommRingCat.of (DualNumber k)))) = ∅ := by
    have hopen : IsOpen ((Scheme.Modules.zeroSchemeIdeal τ).support : Set (Spec (CommRingCat.of (DualNumber k))))ᶜ :=
      (Scheme.Modules.zeroSchemeIdeal τ).support.isClosed.isOpen_compl
    have htop := (IsLocalRing.closed_point_mem_iff (U := ⟨_, hopen⟩)).mp hnot
    have h2 := congrArg SetLike.coe htop
    rw [TopologicalSpace.Opens.coe_top] at h2
    exact Set.compl_univ_iff.mp h2
  have hfr := hN.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 τ ⊤
    (by rw [hsupp]; exact disjoint_bot_right)
  exact Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top_monoidalV2 τ (fun _ : Unit => ⊤) (by simp)
    (fun _ => Scheme.Modules.unitSection ⊤) (fun _ => τ.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1))
    (fun _ => Scheme.Modules.isFrameOn_unitSection ⊤) (fun _ => hfr) (fun _ => rfl)

end dualNumber

section AV

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)

abbrev Pt (f : A ⟶ Spec (CommRingCat.of k)) := SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f

noncomputable abbrev Tm (𝓜 : A.Modules) (x : Pt f) : A.Modules := (Scheme.Modules.pullback (L.translate x)).obj 𝓜

noncomputable abbrev D (𝓜 : A.Modules) (x : Pt f) : A.Modules := Tm L 𝓜 x ⊗ Scheme.Modules.dual 𝓜

theorem left_translation_eq_translate (x : Pt f) :
    letI := L.grpObjOverMk
    (𝟙 (Over.mk f) * (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ schemeHomOverToOverHom x)).left = L.translate x := by
  let := L.grpObjOverMk
  have h := L.overHomEquivSchemeHomOver_mul (Over.mk f) (𝟙 (Over.mk f))
    (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ schemeHomOverToOverHom x)
  have h1 := congrArg Subtype.val h
  rw [overHomEquivSchemeHomOver_apply_coe] at h1
  rw [h1]
  unfold RelativeGroupLaw.translate
  congr 2

theorem schemeHomOverToOverHom_mul (x y : Pt f) :
    letI := L.grpObjOverMk
    letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    schemeHomOverToOverHom (x * y) = schemeHomOverToOverHom x * schemeHomOverToOverHom y := by
  let := L.grpObjOverMk
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  apply overHomToSchemeHomOver_injective
  rw [L.overHomToSchemeHomOver_mul, overHomToSchemeHomOver_schemeHomOverToOverHom,
    overHomToSchemeHomOver_schemeHomOverToOverHom, overHomToSchemeHomOver_schemeHomOverToOverHom]
  rfl

theorem nonempty_square (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (x y : Pt f) :
    letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    Nonempty (Tm L 𝓜 x ⊗ Tm L 𝓜 y ≅ Tm L 𝓜 (x * y) ⊗ 𝓜) := by
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let := L.grpObjOverMk
  have : IsCommMonObj (Over.mk f) := L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr (fun t a b => hc t a b)
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  have hgc : GeometricallyConnected f := by
    have h : geometrically (IrreducibleSpace ·) f := by
      rw [← GeometricallyIrreducible.eq_geometrically]; infer_instance
    refine ⟨fun K _ y Z fst snd hp => ?_⟩
    have : IrreducibleSpace Z := h y fst snd hp
    infer_instance
  obtain ⟨e⟩ := AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso_monoidalV2 k f
    hA.smooth hA.proper hgc 𝓜 h𝓜 (schemeHomOverToOverHom x) (schemeHomOverToOverHom y)
  rw [← schemeHomOverToOverHom_mul L, left_translation_eq_translate L, left_translation_eq_translate L,
    left_translation_eq_translate L] at e
  exact ⟨e⟩

variable (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)

noncomputable def shuffle (P Q R S : A.Modules) : (P ⊗ Q) ⊗ (R ⊗ S) ≅ (P ⊗ R) ⊗ (Q ⊗ S) :=
  α_ P Q (R ⊗ S) ≪≫ whiskerLeftIso P ((α_ Q R S).symm ≪≫ whiskerRightIso (β_ Q R) S ≪≫ α_ R Q S) ≪≫ (α_ P R (Q ⊗ S)).symm

include h𝓜 in
theorem nonempty_D_one : Nonempty (D L 𝓜 (L.one _) ≅ 𝟙_ A.Modules) := by
  obtain ⟨-, ⟨e⟩⟩ := h𝓜.dual_monoidalV2
  have hT : L.translate (L.one _) = 𝟙 A := L.translate_one
  refine ⟨whiskerRightIso ((Scheme.Modules.pullbackCongr hT).app 𝓜 ≪≫ (Scheme.Modules.pullbackId A).app 𝓜) _ ≪≫ e⟩

include h𝓜 in
theorem nonempty_translateModule_iso (x : Pt f) : Nonempty (Tm L 𝓜 x ≅ D L 𝓜 x ⊗ 𝓜) := by
  obtain ⟨-, ⟨e⟩⟩ := h𝓜.dual_monoidalV2
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (e.symm ≪≫ β_ _ _) ≪≫ (α_ _ _ _).symm⟩

include h𝓜 in
theorem nonempty_D_mul (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (x y : Pt f) :
    letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    Nonempty (D L 𝓜 x ⊗ D L 𝓜 y ≅ D L 𝓜 (x * y)) := by
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  obtain ⟨sq⟩ := nonempty_square L hc hA 𝓜 h𝓜 x y
  obtain ⟨-, ⟨e⟩⟩ := h𝓜.dual_monoidalV2
  exact ⟨shuffle _ _ _ _ ≪≫ whiskerRightIso sq _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _)⟩

noncomputable def tensorPowAdd (a : ℕ) : (b : ℕ) → (𝓜.tensorPow a ⊗ 𝓜.tensorPow b ≅ 𝓜.tensorPow (a + b))
  | 0 => ρ_ _
  | b + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorPowAdd a b) 𝓜

include h𝓜 in

theorem nonempty_translateModule_tensorPow (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (x : Pt f) :
    ∀ c : ℕ, letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
      Nonempty (Tm L (𝓜.tensorPow c) x ≅ D L 𝓜 (x ^ c) ⊗ 𝓜.tensorPow c)
  | 0 => by
    let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    obtain ⟨e1⟩ := nonempty_D_one L 𝓜 h𝓜
    refine ⟨Scheme.Modules.pullbackTensorUnitObjIso _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso ?_ _⟩
    rw [pow_zero]
    exact e1.symm
  | c + 1 => by
    let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    obtain ⟨ec⟩ := nonempty_translateModule_tensorPow hc hA x c
    obtain ⟨e1⟩ := nonempty_translateModule_iso L 𝓜 h𝓜 x
    obtain ⟨em⟩ := nonempty_D_mul L 𝓜 h𝓜 hc hA (x ^ c) x
    refine ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (ec ⊗ᵢ e1) ≪≫ shuffle _ _ _ _ ≪≫ whiskerRightIso ?_ _⟩
    rw [pow_succ]
    exact em

noncomputable def TranslateTensorProduct : (m : ℕ) → (Fin m → ℕ) → (Fin m → Pt f) → A.Modules
  | 0, _, _ => 𝟙_ A.Modules
  | m + 1, c, p => Tm L (𝓜.tensorPow (c 0)) (p 0) ⊗ TranslateTensorProduct m (fun i => c i.succ) (fun i => p i.succ)

noncomputable def Sprod : (m : ℕ) → (c : Fin m → ℕ) → (p : Fin m → Pt f) →
    (θ : ∀ i : Fin m, (𝟙_ A.Modules ⟶ 𝓜.tensorPow (c i))) → (𝟙_ A.Modules ⟶ TranslateTensorProduct L 𝓜 m c p)
  | 0, _, _, _ => 𝟙 _
  | m + 1, c, p, θ => (λ_ (𝟙_ A.Modules)).inv ≫
      (Scheme.Modules.pullbackSection (L.translate (p 0)) (θ 0) ⊗ₘ
        Sprod m (fun i => c i.succ) (fun i => p i.succ) (fun i => θ i.succ))

include h𝓜 in
theorem isInvertible_translateTensorProduct : ∀ (m : ℕ) (c : Fin m → ℕ) (p : Fin m → Pt f), Scheme.Modules.IsInvertible (TranslateTensorProduct L 𝓜 m c p)
  | 0, _, _ => Scheme.Modules.isInvertible_unit A
  | m + 1, c, p =>
    ((h𝓜.tensorPow_monoidalV2 (c 0)).pullback _).tensor_monoidalV2 (isInvertible_translateTensorProduct m _ _)

include h𝓜 in

theorem nonempty_translateTensorProduct_iso (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) :
    ∀ (m : ℕ) (c : Fin m → ℕ) (p : Fin m → Pt f),
      Nonempty (TranslateTensorProduct L 𝓜 m c p ≅ D L 𝓜 (L.finComb (𝟙 _) p c) ⊗ 𝓜.tensorPow (∑ i, c i))
  | 0, c, p => by
    obtain ⟨e1⟩ := nonempty_D_one L 𝓜 h𝓜
    have h0 : L.finComb (𝟙 _) p c = L.one _ := by
      simp [RelativeGroupLaw.finComb]
      rfl
    refine ⟨(λ_ _).symm ≪≫ whiskerRightIso ?_ _⟩
    rw [h0]
    exact e1.symm
  | m + 1, c, p => by
    let := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
    obtain ⟨et⟩ := nonempty_translateTensorProduct_iso hc hA m (fun i => c i.succ) (fun i => p i.succ)
    obtain ⟨eh⟩ := nonempty_translateModule_tensorPow L 𝓜 h𝓜 hc hA (p 0) (c 0)
    obtain ⟨em⟩ := nonempty_D_mul L 𝓜 h𝓜 hc hA ((p 0) ^ (c 0)) (L.finComb (𝟙 _) (fun i => p i.succ) (fun i => c i.succ))
    have hf : L.finComb (𝟙 _) p c = (p 0) ^ (c 0) * L.finComb (𝟙 _) (fun i => p i.succ) (fun i => c i.succ) := by
      simp only [RelativeGroupLaw.finComb, List.ofFn_succ, List.prod_cons]
    have hs : (∑ i, c i) = c 0 + ∑ i : Fin m, c i.succ := Fin.sum_univ_succ c
    refine ⟨(eh ⊗ᵢ et) ≪≫ shuffle _ _ _ _ ≪≫ (?_ ⊗ᵢ ?_)⟩
    · rw [hf]; exact em
    · rw [hs]; exact tensorPowAdd 𝓜 _ _

include h𝓜 in

theorem support_Sprod : ∀ (m : ℕ) (c : Fin m → ℕ) (p : Fin m → Pt f) (θ : ∀ i : Fin m, (𝟙_ A.Modules ⟶ 𝓜.tensorPow (c i))),
    ((Scheme.Modules.zeroSchemeIdeal (Sprod L 𝓜 m c p θ)).support : Set A) =
      ⋃ i, (L.translate (p i)).base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal (θ i)).support : Set A)
  | 0, c, p, θ => by
    change ((Scheme.Modules.zeroSchemeIdeal (𝟙 (𝟙_ A.Modules))).support : Set A) = _
    rw [support_zeroSchemeIdeal_eq_empty_of_isIso (Scheme.Modules.isInvertible_unit A)]
    simp
  | m + 1, c, p, θ => by
    have ih := support_Sprod m (fun i => c i.succ) (fun i => p i.succ) (fun i => θ i.succ)
    change (((Scheme.Modules.zeroSchemeIdeal ((λ_ (𝟙_ A.Modules)).inv ≫
      (Scheme.Modules.pullbackSection (L.translate (p 0)) (θ 0) ⊗ₘ
        Sprod L 𝓜 m (fun i => c i.succ) (fun i => p i.succ) (fun i => θ i.succ)))).support : Set A)) = _
    rw [support_zeroSchemeIdeal_tensor ((h𝓜.tensorPow_monoidalV2 (c 0)).pullback _) (isInvertible_translateTensorProduct L 𝓜 h𝓜 m _ _),
      support_zeroSchemeIdeal_pullbackSection _ (h𝓜.tensorPow_monoidalV2 (c 0)), ih]
    ext a
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage]
    rw [Fin.exists_fin_succ]

include h𝓜 in

theorem dualNumber_Sprod : ∀ (m : ℕ) (c : Fin m → ℕ) (p : Fin m → Pt f) (θ : ∀ i : Fin m, (𝟙_ A.Modules ⟶ 𝓜.tensorPow (c i)))
    (T : Spec (CommRingCat.of (DualNumber k)) ⟶ A) (i₀ : Fin m),
    (∀ i : Fin m, i ≠ i₀ → Scheme.Modules.pullbackSection ((oPt k ≫ T) ≫ L.translate (p i)) (θ i) ≠ 0) →
    (Scheme.Modules.pullbackSection T (Sprod L 𝓜 m c p θ) = 0 ↔
      Scheme.Modules.pullbackSection (T ≫ L.translate (p i₀)) (θ i₀) = 0)
  | 0, c, p, θ, T, i₀ => i₀.elim0
  | m + 1, c, p, θ, T, i₀ => by
    intro hunit
    have ih := dualNumber_Sprod m (fun i => c i.succ) (fun i => p i.succ) (fun i => θ i.succ) T
    change Scheme.Modules.pullbackSection T ((λ_ (𝟙_ A.Modules)).inv ≫
      (Scheme.Modules.pullbackSection (L.translate (p 0)) (θ 0) ⊗ₘ
        Sprod L 𝓜 m (fun i => c i.succ) (fun i => p i.succ) (fun i => θ i.succ))) = 0 ↔ _
    rw [pullbackSection_tensor_eq_zero_iff]
    refine Fin.cases ?_ ?_ i₀ hunit
    ·
      intro hunit
      have htail : Scheme.Modules.pullbackSection (oPt k ≫ T)
          (Sprod L 𝓜 m (fun i => c i.succ) (fun i => p i.succ) (fun i => θ i.succ)) ≠ 0 := by
        intro h0
        rw [(isInvertible_translateTensorProduct L 𝓜 h𝓜 m _ _).pullbackSection_eq_zero_iff_mem_support_monoidalV2, ← SetLike.mem_coe,
          support_Sprod L 𝓜 h𝓜] at h0
        simp only [Set.mem_iUnion, Set.mem_preimage] at h0
        obtain ⟨j, hj⟩ := h0
        apply hunit j.succ (Fin.succ_ne_zero j)
        rw [(h𝓜.tensorPow_monoidalV2 _).pullbackSection_eq_zero_iff_mem_support_monoidalV2]
        simpa [Scheme.Hom.comp_base] using hj
      have : IsIso (Scheme.Modules.pullbackSection T
          (Sprod L 𝓜 m (fun i => c i.succ) (fun i => p i.succ) (fun i => θ i.succ))) := by
        apply isIso_of_pullbackSection_oPt_ne_zero ((isInvertible_translateTensorProduct L 𝓜 h𝓜 m _ _).pullback T)
        rwa [Ne, pullbackSection_pullbackSection_eq_zero_iff]
      rw [tensorHom_eq_zero_iff_left, pullbackSection_pullbackSection_eq_zero_iff]
    ·
      intro j hunit
      have hhead : Scheme.Modules.pullbackSection (oPt k)
          (Scheme.Modules.pullbackSection T (Scheme.Modules.pullbackSection (L.translate (p 0)) (θ 0))) ≠ 0 := by
        rw [Ne, pullbackSection_pullbackSection_eq_zero_iff, pullbackSection_pullbackSection_eq_zero_iff]
        exact hunit 0 (Fin.succ_ne_zero j).symm
      have : IsIso (Scheme.Modules.pullbackSection T (Scheme.Modules.pullbackSection (L.translate (p 0)) (θ 0))) :=
        isIso_of_pullbackSection_oPt_ne_zero (((h𝓜.tensorPow_monoidalV2 (c 0)).pullback _).pullback T) _ hhead
      rw [tensorHom_eq_zero_iff_right]
      exact ih j (fun i hi => hunit i.succ (fun h => hi (Fin.succ_injective _ h)))

end AV

end ProductOfTranslatedSections
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one.ProductOfTranslatedSections"

open ProductOfTranslatedSections in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    {m : ℕ} (c : Fin m → ℕ) (p : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hsum : L.finComb (𝟙 (Spec (CommRingCat.of k))) p c = L.one (𝟙 (Spec (CommRingCat.of k))))
    (θ : ∀ i : Fin m, (𝟙_ A.Modules ⟶ 𝓜.tensorPow (c i)))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow (∑ i, c i)) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝,
      (∀ (z : Spec (CommRingCat.of k) ⟶ A), z ≫ f = 𝟙 _ →
        (Scheme.Modules.pullbackSection z s = 0 ↔
          ∃ i : Fin m, Scheme.Modules.pullbackSection (z ≫ L.translate (p i)) (θ i) = 0)) ∧
      (∀ (T : Spec (CommRingCat.of (DualNumber k)) ⟶ A),
        T ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
        ∀ i₀ : Fin m,
          (∀ i : Fin m, i ≠ i₀ →
            Scheme.Modules.pullbackSection
              ((Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ T) ≫ L.translate (p i)) (θ i) ≠ 0) →
          (Scheme.Modules.pullbackSection T s = 0 ↔
            Scheme.Modules.pullbackSection (T ≫ L.translate (p i₀)) (θ i₀) = 0)) := by
  obtain ⟨Φ⟩ := nonempty_translateTensorProduct_iso L 𝓜 h𝓜 hc hA m c p
  obtain ⟨e1⟩ := nonempty_D_one L 𝓜 h𝓜
  rw [hsum] at Φ
  let Ψ : TranslateTensorProduct L 𝓜 m c p ≅ 𝓝 := Φ ≪≫ whiskerRightIso e1 _ ≪≫ λ_ _ ≪≫ e.symm
  refine ⟨Sprod L 𝓜 m c p θ ≫ Ψ.hom, fun z _ => ?_, fun T _ i₀ hunit => ?_⟩
  · rw [pullbackSection_comp_eq_zero_iff,
      (isInvertible_translateTensorProduct L 𝓜 h𝓜 m c p).pullbackSection_eq_zero_iff_mem_support_monoidalV2, ← SetLike.mem_coe,
      support_Sprod L 𝓜 h𝓜]
    simp only [Set.mem_iUnion, Set.mem_preimage]
    refine exists_congr fun i => ?_
    rw [(h𝓜.tensorPow_monoidalV2 (c i)).pullbackSection_eq_zero_iff_mem_support_monoidalV2]
    simp [Scheme.Hom.comp_base]
  · rw [pullbackSection_comp_eq_zero_iff]
    exact dualNumber_Sprod L 𝓜 h𝓜 m c p θ T i₀ hunit
end S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    {m : ℕ} (c : Fin m → ℕ) (p : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hsum : L.finComb (𝟙 (Spec (CommRingCat.of k))) p c = L.one (𝟙 (Spec (CommRingCat.of k))))
    (θ : ∀ i : Fin m, (𝟙_ A.Modules ⟶ 𝓜.tensorPow (c i)))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow (∑ i, c i)) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝,
      (∀ (z : Spec (CommRingCat.of k) ⟶ A), z ≫ f = 𝟙 _ →
        (Scheme.Modules.pullbackSection z s = 0 ↔
          ∃ i : Fin m, Scheme.Modules.pullbackSection (z ≫ L.translate (p i)) (θ i) = 0)) ∧
      (∀ (T : Spec (CommRingCat.of (DualNumber k)) ⟶ A),
        T ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
        ∀ i₀ : Fin m,
          (∀ i : Fin m, i ≠ i₀ →
            Scheme.Modules.pullbackSection
              ((Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ T) ≫ L.translate (p i)) (θ i) ≠ 0) →
          (Scheme.Modules.pullbackSection T s = 0 ↔
            Scheme.Modules.pullbackSection (T ≫ L.translate (p i₀)) (θ i₀) = 0)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one.solution
end
