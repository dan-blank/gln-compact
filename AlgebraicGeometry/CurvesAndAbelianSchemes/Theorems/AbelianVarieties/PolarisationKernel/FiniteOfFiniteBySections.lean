import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerFiniteOfEulerCharacteristic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.FiniteSectionsBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.CechCohomology.JacobianAffineCoverCardinality
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u

namespace FiniteBySectionsNondegenerate

open Opposite

noncomputable def pullbackTensorPowIso {X Y : Scheme.{u}} (φ : X ⟶ Y) (M : Y.Modules) :
    ∀ n : ℕ, (Scheme.Modules.pullback φ).obj (M.tensorPow n) ≅ ((Scheme.Modules.pullback φ).obj M).tensorPow n
  | 0 => Scheme.Modules.pullbackTensorUnitObjIso φ
  | n + 1 => Scheme.Modules.pullbackTensorObjIso φ (M.tensorPow n) M ≪≫
      whiskerRightIso (pullbackTensorPowIso φ M n) ((Scheme.Modules.pullback φ).obj M)

noncomputable def tensorPowMapIso {X : Scheme.{u}} {M M' : X.Modules} (e : M ≅ M') :
    ∀ n : ℕ, M.tensorPow n ≅ M'.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => tensorIso (tensorPowMapIso e n) e

theorem isInvertible_tensorPow {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) :
    ∀ n : ℕ, Scheme.Modules.IsInvertible (M.tensorPow n)
  | 0 => Scheme.Modules.isInvertible_unit X
  | n + 1 => (isInvertible_tensorPow hM n).tensor_monoidalV2 hM

theorem kernelPts_subset_kernelPts_tensorPow (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (𝓛 : A.Modules) (n : ℕ) :
    kernelPts f L 𝓛 ⊆ kernelPts f L (𝓛.tensorPow n) := by
  intro x hx
  obtain ⟨e⟩ := (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L 𝓛 x).mp hx
  exact (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L (𝓛.tensorPow n) x).mpr
    ⟨pullbackTensorPowIso (L.translate x) 𝓛 n ≪≫ tensorPowMapIso e n⟩

theorem finite_setOf_comp_eq_id {k : Type u} [Field k] {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
    [IsFinite π] : {κ : Spec (CommRingCat.of k) ⟶ Y | κ ≫ π = 𝟙 _}.Finite := by
  have : IsAffine Y := isAffine_of_isAffineHom π
  have hfin : π.appTop.hom.Finite := π.finite_appTop

  let ρ : k →+* Γ(Y, ⊤) := π.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let : Algebra k Γ(Y, ⊤) := ρ.toAlgebra
  have hρ : ρ.Finite := by
    refine RingHom.Finite.comp hfin ?_
    exact RingHom.Finite.of_surjective _ (fun y => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, by
      have h := congrArg (fun φ => φ.hom y) (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply] using h⟩)
  have : Module.Finite k Γ(Y, ⊤) := hρ

  have key : ∀ κ : {κ : Spec (CommRingCat.of k) ⟶ Y | κ ≫ π = 𝟙 _}, ∀ z : Γ(Spec (CommRingCat.of k), ⊤),
      κ.1.appTop.hom (π.appTop.hom z) = z := by
    intro κ z
    have h1 : (κ.1 ≫ π).appTop = Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))) := by rw [κ.2]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h1
    have h2 := congrArg (fun φ => φ.hom z) h1
    simpa using h2
  have hinv : ∀ c : k, (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) = c :=
    fun c => by
      have h := congrArg (fun φ => φ.hom c) (Scheme.ΓSpecIso (CommRingCat.of k)).inv_hom_id
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply] using h
  have hinv' : ∀ z, (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom z) = z :=
    fun z => by
      have h := congrArg (fun φ => φ.hom z) (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply] using h
  let Φ : {κ : Spec (CommRingCat.of k) ⟶ Y | κ ≫ π = 𝟙 _} → (Γ(Y, ⊤) →ₐ[k] k) := fun κ =>
    { toRingHom := (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom.comp κ.1.appTop.hom
      commutes' := fun c => by
        show (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (κ.1.appTop.hom (ρ c)) = c
        show (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (κ.1.appTop.hom
          (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = c
        rw [key κ, hinv] }
  have hΦ : Function.Injective Φ := by
    intro κ₁ κ₂ h
    have h1 : ∀ y, (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (κ₁.1.appTop.hom y) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (κ₂.1.appTop.hom y) := fun y => congrArg (fun ψ => ψ y) h
    have h2 : κ₁.1.appTop = κ₂.1.appTop := by
      ext y
      have h3 := congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom w) (h1 y)
      simp only [hinv'] at h3
      exact h3
    apply Subtype.ext
    have h5 := Scheme.toSpecΓ_naturality κ₁.1
    have h6 := Scheme.toSpecΓ_naturality κ₂.1
    rw [h2] at h5
    rw [← h6] at h5
    exact (cancel_mono Y.toSpecΓ).mp h5
  have : Finite {κ : Spec (CommRingCat.of k) ⟶ Y | κ ≫ π = 𝟙 _} := Finite.of_injective Φ hΦ
  exact Set.toFinite _

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_σ_ne_zero {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules} {f : X ⟶ Spec (.of R)}
    {N : ℕ} (𝔓 : M.ProjPresentation f N) [Nonempty X] : ∃ i, 𝔓.σ i ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcov := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R) (ProjSpace.irrelevant_le_span_X R N)
  have hx : 𝔓.toProj.base x ∈ (⊤ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).Opens) := trivial
  rw [← hcov] at hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨i, fun h0 => ?_⟩
  let V : X.Opens := 𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)
  have hxV : x ∈ V := hi
  have hbij := 𝔓.frame i V le_rfl
  have hres : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (𝔓.σ i) = 0 := by rw [h0, map_zero]
  have hsub : Subsingleton Γ(X, V) := ⟨fun a b => hbij.1 (by simp only [hres, smul_zero])⟩
  have : Nontrivial Γ(X, V) := (X.presheaf.germ V x hxV).hom.domain_nontrivial
  exact false_of_nontrivial_of_subsingleton Γ(X, V)

theorem exists_unit_hom_ne_zero_of_section {X : Scheme.{0}} (M : X.Modules) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    ∃ φ : 𝟙_ X.Modules ⟶ M, φ ≠ 0 := by
  let σ : M.val.sections := PresheafOfModules.sectionsMk
    (fun U => M.presheaf.map (homOfLE (le_top (a := U.unop))).op s)
    (fun U V g => by
      show M.presheaf.map g (M.presheaf.map (homOfLE (le_top (a := U.unop))).op s) =
        M.presheaf.map (homOfLE (le_top (a := V.unop))).op s
      rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
      congr 1)
  refine ⟨M.unitHomEquiv.symm σ, fun h => hs ?_⟩
  have h1 := SheafOfModules.unitHomEquiv_apply_coe M (M.unitHomEquiv.symm σ) (op ⊤)
  rw [Equiv.apply_symm_apply, h] at h1
  have h2 : σ.val (op ⊤) = s := by
    show M.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op s = s
    rw [show (homOfLE (le_top (a := (⊤ : X.Opens)))).op = 𝟙 (op ⊤) from Subsingleton.elim _ _, M.presheaf.map_id]
    rfl
  rw [← h2, h1]
  show ((0 : 𝟙_ X.Modules ⟶ M).app ⊤) (1 : Γ(X, ⊤)) = 0
  rw [Scheme.Modules.Hom.zero_app]
  rfl

theorem app_top_one_ne_zero {X : Scheme.{0}} {M : X.Modules} (φ : 𝟙_ X.Modules ⟶ M) (hφ : φ ≠ 0) :
    (φ.app ⊤) (1 : Γ(X, ⊤)) ≠ 0 := by
  intro h
  apply hφ
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
  have hU : (1 : X.ringCatSheaf.val.obj U) =
      (SheafOfModules.unit X.ringCatSheaf).val.map (homOfLE (le_top (a := U.unop))).op (1 : X.ringCatSheaf.val.obj (op ⊤)) :=
    (PresheafOfModules.unit_map_one _ (homOfLE (le_top (a := U.unop))).op).symm
  have h' : (φ.val.app (op ⊤)) (1 : X.ringCatSheaf.val.obj (op ⊤)) = 0 := h
  have h'' : ((0 : 𝟙_ X.Modules ⟶ M).val.app (op ⊤)) (1 : X.ringCatSheaf.val.obj (op ⊤)) = 0 := by
    show ((0 : 𝟙_ X.Modules ⟶ M).app ⊤) _ = 0
    rw [Scheme.Modules.Hom.zero_app]; rfl
  rw [hU, PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
  exact congrArg (fun y => (M.val.map (homOfLE (le_top (a := U.unop))).op) y) (h'.trans h''.symm)

theorem exists_ne_zero_pullback_of_isIso {X X' : Scheme.{u}} (ψ : X ⟶ X') [IsIso ψ] (𝓕 : X'.Modules)
    (s : 𝟙_ X'.Modules ⟶ 𝓕) (hs : s ≠ 0) :
    ∃ t : 𝟙_ X.Modules ⟶ (Scheme.Modules.pullback ψ).obj 𝓕, t ≠ 0 := by
  refine ⟨(Scheme.Modules.pullbackTensorUnitObjIso ψ).inv ≫ (Scheme.Modules.pullback ψ).map s, ?_⟩
  intro h
  apply hs
  have h1 : (Scheme.Modules.pullback ψ).map s = 0 := by
    have : (Scheme.Modules.pullback ψ).map s =
        (Scheme.Modules.pullbackTensorUnitObjIso ψ).hom ≫
          ((Scheme.Modules.pullbackTensorUnitObjIso ψ).inv ≫ (Scheme.Modules.pullback ψ).map s) := by simp
    rw [this, h, comp_zero]
  let E : Scheme.Modules.pullback ψ ⋙ Scheme.Modules.pullback (inv ψ) ≅ 𝟭 X'.Modules :=
    Scheme.Modules.pullbackComp (inv ψ) ψ ≪≫ Scheme.Modules.pullbackCongr (IsIso.inv_hom_id ψ) ≪≫
      Scheme.Modules.pullbackId X'
  have h2 : (Scheme.Modules.pullback ψ ⋙ Scheme.Modules.pullback (inv ψ)).map s = 0 := by
    show (Scheme.Modules.pullback (inv ψ)).map ((Scheme.Modules.pullback ψ).map s) = 0
    rw [h1, Functor.map_zero]
  have h3 := E.hom.naturality s
  rw [h2, zero_comp, Functor.id_map] at h3
  have h4 : E.hom.app _ ≫ s = 0 := h3.symm
  have : s = E.inv.app _ ≫ (E.hom.app _ ≫ s) := by
    rw [← Category.assoc, ← NatTrans.comp_app, E.inv_hom_id, NatTrans.id_app, Category.id_comp]
  rw [this]
  exact (congrArg (fun x => E.inv.app _ ≫ x) h4).trans comp_zero

theorem geomFibreH0Finrank_id_pos (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (hA : AbelianSchemePropertyBundle k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (s : 𝟙_ A.Modules ⟶ 𝓛) (hs : s ≠ 0) :
    0 < Scheme.Modules.geomFibreH0Finrank f 𝓛 k (RingHom.id k) := by
  let gk := Spec.map (CommRingCat.ofHom (RingHom.id k))
  let X := pullback f gk
  let p₁ : X ⟶ A := pullback.fst f gk
  have hι : gk = 𝟙 (Spec (CommRingCat.of k)) := by
    show Spec.map (CommRingCat.ofHom (RingHom.id k)) = _
    rw [CommRingCat.ofHom_id]; exact Spec.map_id _
  have : IsIso gk := by rw [hι]; infer_instance
  have : IsIso p₁ := inferInstance
  let algX : Algebra k Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.snd f gk).appLE ⊤ ⊤ le_top).hom.toAlgebra
  let mod₀ : Module k Γ((Scheme.Modules.pullback p₁).obj 𝓛, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
  have hfin : Module.Finite k Γ((Scheme.Modules.pullback p₁).obj 𝓛, ⊤) :=
    Scheme.Modules.IsInvertible.finite_sections_pullback_fst_of_abelianSchemePropertyBundle k f hA 𝓛 h𝓛 k (RingHom.id k)
  obtain ⟨t, ht⟩ := exists_ne_zero_pullback_of_isIso p₁ 𝓛 s hs
  have hne := app_top_one_ne_zero t ht
  have : Nontrivial Γ((Scheme.Modules.pullback p₁).obj 𝓛, ⊤) := nontrivial_of_ne _ _ hne
  show 0 < Module.finrank k Γ((Scheme.Modules.pullback p₁).obj 𝓛, ⊤)
  exact Module.finrank_pos

end FiniteBySectionsNondegenerate

open FiniteBySectionsNondegenerate in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hfs : 𝓛.FiniteBySections f) :
    (kernelPts f L 𝓛).Finite ∧
      ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k'), 0 < Scheme.Modules.geomFibreH0Finrank f 𝓛 k' sk := by
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : SmoothOfRelativeDimension g f := L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g hdim

  let e0 : Spec (CommRingCat.of k) ⟶ A := (L.one (𝟙 _)).1
  have : Nonempty A := ⟨e0.base (⊥ : PrimeSpectrum k)⟩
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  have : IsIntegral A := GeometricallyIntegral.isIntegral_of_subsingleton f
  have hd : topologicalKrullDim A = g :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f g) (SmoothOfRelativeDimension.le_topologicalKrullDim f g)

  obtain ⟨N, 𝔓, h𝔓⟩ := hfs
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨𝒦, -⟩ := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq k f hA g
    obtain ⟨q, hq, hχ⟩ :=
      Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq_monoidalV2
        f g hd 𝓛 h𝓛 ⟨N, 𝔓, h𝔓⟩ 𝒦
    have hq0 : q ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hq; exact lt_irrefl _ hq
    obtain ⟨m, hqm⟩ : ∃ m : ℕ, q.eval ((m : ℕ) : ℚ) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hq0
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : Set.Infinite (Set.range (fun n : ℕ => (n : ℚ))) :=
        Set.infinite_range_of_injective Nat.cast_injective
      exact hinf.mono (by rintro _ ⟨n, rfl⟩; exact hcon n)
    have h𝓛m : Scheme.Modules.IsInvertible (𝓛.tensorPow m) := isInvertible_tensorPow h𝓛 m
    have hχm : (OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 ≠ 0 := by
      intro h; apply hqm; rw [← hχ m, h]; simp
    obtain ⟨KL, ι, _, hιf, hK⟩ :=
      RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
        k L hA (𝓛.tensorPow m) h𝓛m 𝒦 hχm
    have : IsFinite (ι ≫ f) := hιf
    have hS := finite_setOf_comp_eq_id (ι ≫ f)
    have hKm : (kernelPts f L (𝓛.tensorPow m)).Finite := by
      refine Set.Finite.of_injOn (f := fun x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f => x.1)
        (t := (fun κ => κ ≫ ι) '' {κ : Spec (CommRingCat.of k) ⟶ KL | κ ≫ (ι ≫ f) = 𝟙 _}) ?_
        (Subtype.val_injective.injOn) (hS.image _)
      intro x hx
      obtain ⟨κ, hκ⟩ := (hK (𝟙 _) x).mpr hx
      refine ⟨κ, ?_, hκ⟩
      show κ ≫ (ι ≫ f) = 𝟙 _
      rw [← Category.assoc, hκ, x.2]
    exact hKm.subset (kernelPts_subset_kernelPts_tensorPow k f L 𝓛 m)
  ·
    intro k' _ _ sk
    obtain ⟨i, hi⟩ := exists_σ_ne_zero 𝔓
    obtain ⟨s, hs⟩ := exists_unit_hom_ne_zero_of_section 𝓛 (𝔓.σ i) hi
    have hred := Scheme.Modules.geomFibreH0Finrank_comp_eq f 𝓛 h𝓛 k k' (RingHom.id k) sk
    rw [RingHom.comp_id] at hred
    rw [hred]
    exact geomFibreH0Finrank_id_pos k f hA 𝓛 h𝓛 s hs
end S_AlgebraicGeometry_Polarisation_kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hfs : 𝓛.FiniteBySections f) :
    (kernelPts f L 𝓛).Finite ∧
      ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k'), 0 < Scheme.Modules.geomFibreH0Finrank f 𝓛 k' sk := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections.solution
end
