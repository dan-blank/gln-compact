import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.FormalGroups.GroupLawOfFunctor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.FormalGroups.HomOfNaturalTransformation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_exists_formallySmooth_chart_of_section

set_option autoImplicit false

universe u v

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace SmoothChartOfSectionP3

section ConormalOfSection

open TensorProduct KaehlerDifferential

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

theorem kerCotangentToTensor_bijective_of_section (ε : B →ₐ[R] R) :
    letI : Algebra B R := ε.toRingHom.toAlgebra
    haveI : IsScalarTower R B R := IsScalarTower.of_algebraMap_eq fun r => (ε.commutes r).symm
    Function.Bijective (kerCotangentToTensor R B R) := by
  let : Algebra B R := ε.toRingHom.toAlgebra
  have : IsScalarTower R B R := IsScalarTower.of_algebraMap_eq fun r => (ε.commutes r).symm
  have hsurj : Function.Surjective (algebraMap B R) := fun r => ⟨algebraMap R B r, ε.commutes r⟩
  constructor
  ·
    obtain ⟨⟨l, hl⟩⟩ : Nonempty { l // l ∘ₗ (kerCotangentToTensor R B R) = LinearMap.id } :=
      ⟨(retractionKerCotangentToTensorEquivSection (R := R) (P := B) (S := R) hsurj).symm
        ⟨Algebra.ofId R _, Subsingleton.elim _ _⟩⟩
    intro a b hab
    have ha := LinearMap.congr_fun hl a
    have hb := LinearMap.congr_fun hl b
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  ·
    intro t
    have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R B R hsurj
    have ht : KaehlerDifferential.mapBaseChange R B R t = 0 := Subsingleton.elim _ _
    exact (hex t).mp ht

theorem exists_conormal_basis [Module.Free B Ω[B⁄R]] [Module.Finite B Ω[B⁄R]] (ε : B →ₐ[R] R) :
    ∃ (g : ℕ) (x : Fin g → B), (∀ j, ε (x j) = 0) ∧
      (RingHom.ker ε ≤ Ideal.span (Set.range x) ⊔ RingHom.ker ε ^ 2) ∧
      (∀ c : Fin g → R, (∑ j, c j • x j) ∈ RingHom.ker ε ^ 2 → c = 0) := by
  classical
  let : Algebra B R := ε.toRingHom.toAlgebra
  have : IsScalarTower R B R := IsScalarTower.of_algebraMap_eq fun r => (ε.commutes r).symm
  set I : Ideal B := RingHom.ker (algebraMap B R) with hI
  have hIε : RingHom.ker ε = I := rfl

  let κ : I.Cotangent ≃ₗ[B] R ⊗[B] Ω[B⁄R] :=
    LinearEquiv.ofBijective _ (kerCotangentToTensor_bijective_of_section ε)
  let κR : I.Cotangent ≃ₗ[R] R ⊗[B] Ω[B⁄R] := κ.restrictScalars R

  let β := Module.Free.chooseBasis B Ω[B⁄R]
  let ιT := Module.Free.ChooseBasisIndex B Ω[B⁄R]
  let βR : Module.Basis ιT R (R ⊗[B] Ω[B⁄R]) := β.baseChange R
  let g : ℕ := Fintype.card ιT
  let eFin : ιT ≃ Fin g := Fintype.equivFin ιT
  let bI : Module.Basis (Fin g) R I.Cotangent := (βR.map κR.symm).reindex eFin

  have hlift : ∀ j : Fin g, ∃ y : I, I.toCotangent y = bI j := fun j =>
    I.toCotangent_surjective (bI j)
  choose y hy using hlift
  refine ⟨g, fun j => (y j : B), fun j => (y j).2, ?_, ?_⟩
  ·
    rw [hIε]
    intro b hb
    have hrepr := bI.sum_repr (I.toCotangent ⟨b, hb⟩)
    have hdiff : (⟨b, hb⟩ : I) - ∑ j, (bI.repr (I.toCotangent ⟨b, hb⟩) j) • y j ∈
        LinearMap.ker I.toCotangent := by
      rw [LinearMap.mem_ker, map_sub, map_sum]
      simp_rw [LinearMap.map_smul_of_tower, hy]
      rw [hrepr, sub_self]
    rw [Ideal.mem_toCotangent_ker] at hdiff
    have hb' : b = (∑ j, (bI.repr (I.toCotangent ⟨b, hb⟩) j) • (y j : B)) +
        (((⟨b, hb⟩ : I) - ∑ j, (bI.repr (I.toCotangent ⟨b, hb⟩) j) • y j : I) : B) := by
      simp
    rw [hb']
    refine Submodule.add_mem_sup (Ideal.sum_mem _ fun j _ => ?_) hdiff
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  ·
    intro c hc
    rw [hIε] at hc
    have hmem : (∑ j, c j • (y j : B)) ∈ I :=
      I.sum_mem fun j _ => by rw [Algebra.smul_def]; exact I.mul_mem_left _ (y j).2
    have h0 : I.toCotangent ⟨_, hmem⟩ = 0 := (I.toCotangent_eq_zero _).mpr hc
    have hsum : (⟨_, hmem⟩ : I) = ∑ j, c j • y j := by
      apply Subtype.ext; simp
    rw [hsum, map_sum] at h0
    simp_rw [LinearMap.map_smul_of_tower, hy] at h0
    exact funext fun j => by
      simpa using (Fintype.linearIndependent_iff.mp bI.linearIndependent c h0 j)

end ConormalOfSection

section Geometry

variable {R : Type u} [CommRing R] {A : Scheme.{u}}

local notation "SR" => Spec (CommRingCat.of R)

theorem exists_chart (f : A ⟶ SR) [Smooth f] (s : SR ⟶ A) (hs : s ≫ f = 𝟙 _) (p : SR) :
    ∃ (r : Γ(SR, ⊤)) (W : A.Opens) (_ : IsAffineOpen W) (eW : W ≤ f ⁻¹ᵁ (SR).basicOpen r),
      p ∈ (SR).basicOpen r ∧ (SR).basicOpen r ≤ s ⁻¹ᵁ W ∧
        (f.appLE ((SR).basicOpen r) W eW).hom.IsStandardSmooth := by
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ := Smooth.exists_isStandardSmooth f (s p)
  have hfs : f (s p) = p := by
    rw [← Scheme.Hom.comp_apply, hs]; rfl
  have hpU : p ∈ U := by
    have : f (s p) ∈ U := e hxV
    rwa [hfs] at this

  obtain ⟨r, hrle, hpr⟩ :=
    (isAffineOpen_top SR).exists_basicOpen_le ⟨p, (show p ∈ U ⊓ s ⁻¹ᵁ V from ⟨hpU, hxV⟩)⟩ trivial

  let rU : Γ(SR, U) := (SR).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r
  have hDU : (SR).basicOpen rU = (SR).basicOpen r := by
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.mpr (hrle.trans inf_le_left)

  let W : A.Opens := A.basicOpen (f.appLE U V e rU)
  have hW : IsAffineOpen W := hV.basicOpen _
  have hWeq : W = V ⊓ f ⁻¹ᵁ (SR).basicOpen rU := by
    simp only [W, Scheme.Hom.appLE, CommRingCat.comp_apply]
    rw [Scheme.basicOpen_res, Scheme.preimage_basicOpen]
  have eW' : W ≤ f ⁻¹ᵁ (SR).basicOpen rU := hWeq ▸ inf_le_right
  have key := AlgebraicGeometry.IsAffineOpen.appLE_eq_away_map f hU hV e rU
  have hstdW : (f.appLE ((SR).basicOpen rU) W eW').hom.IsStandardSmooth := by
    have := hU.isLocalization_basicOpen rU
    have := hV.isLocalization_basicOpen (f.appLE U V e rU)
    rw [key]
    exact RingHom.isStandardSmooth_localizationPreserves.away _ _ _ _ hstd
  have eW : W ≤ f ⁻¹ᵁ (SR).basicOpen r := hDU ▸ eW'
  refine ⟨r, W, hW, eW, hpr, ?_, ?_⟩
  ·
    rw [hWeq, hDU]
    intro q hq
    refine ⟨hrle hq |>.2, ?_⟩
    show f (s q) ∈ (SR).basicOpen r
    rw [← Scheme.Hom.comp_apply, hs]
    exact hq
  · exact (f.appLE_congr eW' hDU rfl (fun g => g.hom.IsStandardSmooth)).mp hstdW

noncomputable def rho (r : Γ(SR, ⊤)) : CommRingCat.of R ⟶ Γ(SR, (SR).basicOpen r) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (SR).presheaf.map (homOfLE ((SR).basicOpen_le r)).op

theorem fromSpec_basicOpen_eq (r : Γ(SR, ⊤)) :
    ((isAffineOpen_top SR).basicOpen r).fromSpec = Spec.map (rho r) := by
  rw [← IsAffineOpen.map_fromSpec (isAffineOpen_top SR) ((isAffineOpen_top SR).basicOpen r)
    (homOfLE ((SR).basicOpen_le r)).op, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

theorem isLocalization_rho (r : Γ(SR, ⊤)) :
    @IsLocalization.Away R _ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r)
      Γ(SR, (SR).basicOpen r) _ (rho r).hom.toAlgebra := by
  have h := IsLocalization.isLocalization_of_base_ringEquiv (.powers r) Γ(SR, (SR).basicOpen r)
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  rw [Submonoid.map_powers] at h
  exact h

theorem appLE_section_comp (f : A ⟶ SR) (s : SR ⟶ A) (hs : s ≫ f = 𝟙 _)
    (D : (SR).Opens) (W : A.Opens) (eW : W ≤ f ⁻¹ᵁ D) (hsW : D ≤ s ⁻¹ᵁ W) :
    (s.appLE W D hsW).hom.comp (f.appLE D W eW).hom = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  have : ∀ (g : SR ⟶ SR) (_ : g = 𝟙 _) (e'), (g.appLE D D e').hom = RingHom.id _ := by
    rintro g rfl e'
    simp [Scheme.Hom.appLE]
    rfl
  exact this _ hs _

theorem fromSpec_comp (f : A ⟶ SR) (r : Γ(SR, ⊤)) (W : A.Opens) (hW : IsAffineOpen W)
    (eW : W ≤ f ⁻¹ᵁ (SR).basicOpen r) :
    hW.fromSpec ≫ f =
      Spec.map (f.appLE ((SR).basicOpen r) W eW) ≫ Spec.map (rho r) := by
  rw [← fromSpec_basicOpen_eq, IsAffineOpen.SpecMap_appLE_fromSpec]

theorem section_fromSpec (s : SR ⟶ A) (r : Γ(SR, ⊤)) (W : A.Opens) (hW : IsAffineOpen W)
    (hsW : (SR).basicOpen r ≤ s ⁻¹ᵁ W) :
    Spec.map (s.appLE W ((SR).basicOpen r) hsW) ≫ hW.fromSpec = Spec.map (rho r) ≫ s := by
  rw [← fromSpec_basicOpen_eq, IsAffineOpen.SpecMap_appLE_fromSpec]

end Geometry

section Points

variable {A : Scheme.{u}}

noncomputable def toHom (W : A.Opens) {C : Type u} [CommRing C] (φ : Γ(A, W) →+* C) :
    Γ(A, W) ⟶ CommRingCat.of C :=
  CommRingCat.ofHom φ

@[scoped simp] theorem toHom_hom (W : A.Opens) {C : Type u} [CommRing C] (φ : Γ(A, W) →+* C) :
    (toHom W φ).hom = φ := rfl

theorem toHom_comp (W : A.Opens) {C C' : Type u} [CommRing C] [CommRing C']
    (φ : Γ(A, W) →+* C) (ψ : C →+* C') :
    toHom W (ψ.comp φ) = toHom W φ ≫ CommRingCat.ofHom ψ := rfl

noncomputable def iotaHom {W : A.Opens} (hW : IsAffineOpen W) {C : Type u} [CommRing C]
    (φ : Γ(A, W) →+* C) : Spec (CommRingCat.of C) ⟶ A :=
  Spec.map (toHom W φ) ≫ hW.fromSpec

theorem iotaHom_comp {W : A.Opens} (hW : IsAffineOpen W) {C C' : Type u} [CommRing C]
    [CommRing C'] (φ : Γ(A, W) →+* C) (ψ : C →+* C') :
    iotaHom hW (ψ.comp φ) = Spec.map (CommRingCat.ofHom ψ) ≫ iotaHom hW φ := by
  simp only [iotaHom, toHom_comp, Spec.map_comp, Category.assoc]

theorem iotaHom_injective {W : A.Opens} (hW : IsAffineOpen W) {C : Type u} [CommRing C] :
    Function.Injective (iotaHom (C := C) hW) := by
  intro φ₁ φ₂ h
  have h1 : Spec.map (toHom W φ₁) = Spec.map (toHom W φ₂) :=
    (cancel_mono hW.fromSpec).mp h
  have h2 := Spec.map_injective h1
  exact congrArg CommRingCat.Hom.hom h2

theorem range_comp_quotient_eq {C : Type u} [CommRing C] (J : Ideal C) (hJ : IsNilpotent J)
    (P : Spec (CommRingCat.of C) ⟶ A) :
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P) = Set.range P := by
  have hle : J ≤ nilradical C := by
    obtain ⟨n, hn⟩ := hJ
    intro x hx
    exact mem_nilradical.mpr ⟨n, by
      have := Ideal.pow_mem_pow hx n
      rw [hn] at this
      simpa using this⟩
  have hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hle).2
  ext y
  simp only [Set.mem_range, Scheme.Hom.comp_apply]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ := hsurj q
    exact ⟨q', rfl⟩

theorem exists_iotaHom_eq {W : A.Opens} (hW : IsAffineOpen W) {C : Type u} [CommRing C]
    (P : Spec (CommRingCat.of C) ⟶ A) (hP : Set.range P ⊆ Set.range hW.fromSpec) :
    ∃ φ : Γ(A, W) →+* C, iotaHom hW φ = P := by
  let l := IsOpenImmersion.lift hW.fromSpec P hP
  refine ⟨(Spec.preimage l).hom, ?_⟩
  simp only [iotaHom]
  have : toHom W (Spec.preimage l).hom = Spec.preimage l := rfl
  rw [this, Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem range_iotaHom_subset {W : A.Opens} (hW : IsAffineOpen W) {C : Type u} [CommRing C]
    (φ : Γ(A, W) →+* C) : Set.range (iotaHom hW φ) ⊆ Set.range hW.fromSpec := by
  rintro _ ⟨q, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ q).symm⟩

end Points

section Package

variable {R : Type u} [CommRing R] {A : Scheme.{u}}

local notation "SR" => Spec (CommRingCat.of R)

theorem iotaHom_comp_structure (f : A ⟶ SR) (r : Γ(SR, ⊤)) (W : A.Opens) (hW : IsAffineOpen W)
    (eW : W ≤ f ⁻¹ᵁ (SR).basicOpen r) {C : Type u} [CommRing C] (φ : Γ(A, W) →+* C) :
    iotaHom hW φ ≫ f = Spec.map (rho r ≫ f.appLE ((SR).basicOpen r) W eW ≫ toHom W φ) := by
  simp only [iotaHom, Category.assoc, fromSpec_comp f r W hW eW, Spec.map_comp]

theorem chart_package (f : A ⟶ SR) (s : SR ⟶ A) (hs : s ≫ f = 𝟙 _) (r : Γ(SR, ⊤))
    (W : A.Opens) (hW : IsAffineOpen W) (eW : W ≤ f ⁻¹ᵁ (SR).basicOpen r)
    (hsW : (SR).basicOpen r ≤ s ⁻¹ᵁ W)
    (hstd : (f.appLE ((SR).basicOpen r) W eW).hom.IsStandardSmooth)
    (Rᵢ : Type u) [CommRing Rᵢ] [Algebra R Rᵢ]
    [IsLocalization.Away ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r) Rᵢ] :
    ∃ (g : ℕ) (B : Type u) (_ : CommRing B) (_ : Algebra Rᵢ B) (_ : Algebra.FormallySmooth Rᵢ B)
      (ε : B →ₐ[Rᵢ] Rᵢ) (x : Fin g → B)
      (ι : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C],
        (B →ₐ[Rᵢ] C) →
          SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))) f),
      (∀ j, ε (x j) = 0) ∧
      (RingHom.ker ε ≤ Ideal.span (Set.range x) ⊔ RingHom.ker ε ^ 2) ∧
      (∀ c : Fin g → Rᵢ, (∑ j, c j • x j) ∈ RingHom.ker ε ^ 2 → c = 0) ∧
      (∀ (C C' : Type u) [CommRing C] [Algebra Rᵢ C] [CommRing C'] [Algebra Rᵢ C']
        (ψ : C →ₐ[Rᵢ] C') (φ : B →ₐ[Rᵢ] C),
          (ι C' (ψ.comp φ)).1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (ι C φ).1) ∧
      (∀ (C : Type u) [CommRing C] [Algebra Rᵢ C], Function.Injective (ι C)) ∧
      ((ι Rᵢ ε).1 = Spec.map (CommRingCat.ofHom (algebraMap R Rᵢ)) ≫ s) ∧
      (∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C), IsNilpotent J →
        ∀ (P : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))) f)
          (φ₀ : B →ₐ[Rᵢ] C ⧸ J),
          (ι (C ⧸ J) φ₀).1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 →
            ∃ φ : B →ₐ[Rᵢ] C, ι C φ = P) := by
  classical

  let R₀ : Type u := Γ(SR, (SR).basicOpen r)
  let B₀ : Type u := Γ(A, W)
  let φ₀ : R₀ →+* B₀ := (f.appLE ((SR).basicOpen r) W eW).hom
  let ε₀ : B₀ →+* R₀ := (s.appLE W ((SR).basicOpen r) hsW).hom
  have hεφ : ε₀.comp φ₀ = RingHom.id R₀ := appLE_section_comp f s hs _ W eW hsW

  let algR : Algebra R R₀ := (rho r).hom.toAlgebra
  have : IsLocalization.Away ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r) R₀ :=
    isLocalization_rho r
  let e : Rᵢ ≃ₐ[R] R₀ :=
    IsLocalization.algEquiv (.powers ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r)) Rᵢ R₀
  have he : ∀ y : R, e (algebraMap R Rᵢ y) = (rho r).hom y := fun y => e.commutes y
  have hloc : ∀ (C : Type u) [CommRing C] (g₁ g₂ : Rᵢ →+* C),
      g₁.comp (algebraMap R Rᵢ) = g₂.comp (algebraMap R Rᵢ) → g₁ = g₂ :=
    fun C _ g₁ g₂ h =>
      IsLocalization.ringHom_ext (.powers ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r)) h

  let φᵢ : Rᵢ →+* B₀ := φ₀.comp (e : Rᵢ →+* R₀)
  let algB : Algebra Rᵢ B₀ := φᵢ.toAlgebra
  have hstdᵢ : φᵢ.IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.2 φ₀ e.toRingEquiv hstd
  have : Algebra.IsStandardSmooth Rᵢ B₀ := hstdᵢ.toAlgebra
  have hFS : Algebra.FormallySmooth Rᵢ B₀ := inferInstance
  have : Module.Free B₀ Ω[B₀⁄Rᵢ] := inferInstance
  have : Module.Finite B₀ Ω[B₀⁄Rᵢ] := inferInstance

  let εᵢ : B₀ →ₐ[Rᵢ] Rᵢ :=
    { toRingHom := (e.symm : R₀ →+* Rᵢ).comp ε₀
      commutes' := fun y => by
        change e.symm (ε₀ (φ₀ (e y))) = y
        have := congrArg (fun h : R₀ →+* R₀ => h (e y)) hεφ
        simp only [RingHom.comp_apply, RingHom.id_apply] at this
        rw [this]
        exact e.symm_apply_apply y }
  have hεᵢ : (εᵢ : B₀ →+* Rᵢ) = (e.symm : R₀ →+* Rᵢ).comp ε₀ := rfl
  obtain ⟨g, x, hx, hgen, hind⟩ := exists_conormal_basis εᵢ

  have hover : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (φ : B₀ →ₐ[Rᵢ] C),
      iotaHom hW (φ : B₀ →+* C) ≫ f =
        Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ))) := by
    intro C _ _ φ
    rw [iotaHom_comp_structure f r W hW eW]
    congr 1
    ext y
    change φ (φ₀ ((rho r).hom y)) = algebraMap Rᵢ C (algebraMap R Rᵢ y)
    rw [← he, ← φ.commutes]
    rfl
  let ι : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C], (B₀ →ₐ[Rᵢ] C) →
      SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))) f :=
    fun C _ _ φ => ⟨iotaHom hW (φ : B₀ →+* C), hover C φ⟩
  have hι : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (φ : B₀ →ₐ[Rᵢ] C),
      (ι C φ).1 = iotaHom hW (φ : B₀ →+* C) := fun C _ _ φ => rfl
  refine ⟨g, B₀, inferInstance, algB, hFS, εᵢ, x, ι, hx, hgen, hind, ?_, ?_, ?_, ?_⟩
  ·
    intro C C' _ _ _ _ ψ φ
    rw [hι, hι]
    exact iotaHom_comp hW (φ : B₀ →+* C) (ψ : C →+* C')
  ·
    intro C _ _ φ₁ φ₂ h
    have h1 : iotaHom hW (φ₁ : B₀ →+* C) = iotaHom hW (φ₂ : B₀ →+* C) := by
      rw [← hι, ← hι, h]
    exact AlgHom.coe_ringHom_injective (iotaHom_injective hW h1)
  ·
    rw [hι, hεᵢ, iotaHom_comp]
    have h1 : iotaHom hW ε₀ = Spec.map (rho r) ≫ s := section_fromSpec s r W hW hsW
    rw [h1, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext y
    change e.symm ((rho r).hom y) = algebraMap R Rᵢ y
    rw [← he]
    exact e.symm_apply_apply _
  ·
    intro C _ _ J hJ P ψ₀ hψ₀
    have hrange : Set.range P.1 ⊆ Set.range hW.fromSpec := by
      rw [← range_comp_quotient_eq J hJ P.1, ← hψ₀, hι]
      exact range_iotaHom_subset hW _
    obtain ⟨φr, hφr⟩ := exists_iotaHom_eq hW P.1 hrange

    have hcomm : φr.comp (algebraMap Rᵢ B₀) = algebraMap Rᵢ C := by
      apply hloc
      have h1 := iotaHom_comp_structure f r W hW eW φr
      rw [hφr, P.2] at h1
      have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)

      ext y
      have h3 := congrArg (fun h : R →+* C => h y) h2
      simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply, toHom_hom] at h3
      show φr (φ₀ (e (algebraMap R Rᵢ y))) = algebraMap Rᵢ C (algebraMap R Rᵢ y)
      rw [he, h3]
    let φ : B₀ →ₐ[Rᵢ] C :=
      { toRingHom := φr
        commutes' := fun y => congrArg (fun h : Rᵢ →+* C => h y) hcomm }
    refine ⟨φ, Subtype.ext ?_⟩
    rw [hι]
    exact hφr

end Package

section Main

variable {R : Type u} [CommRing R] {A : Scheme.{u}}

local notation "SR" => Spec (CommRingCat.of R)

theorem _root_.AlgebraicGeometry.Smooth.exists_formallySmooth_chart_of_section {f : A ⟶ SR} (hf : Smooth f) (s : SR ⟶ A) (hs : s ≫ f = 𝟙 _) :
    ∃ (n : ℕ) (a : Fin n → R), Ideal.span (Set.range a) = ⊤ ∧
      ∀ (i : Fin n) (Rᵢ : Type u) [CommRing Rᵢ] [Algebra R Rᵢ] [IsLocalization.Away (a i) Rᵢ],
        ∃ (g : ℕ) (B : Type u) (_ : CommRing B) (_ : Algebra Rᵢ B) (_ : Algebra.FormallySmooth Rᵢ B)
          (ε : B →ₐ[Rᵢ] Rᵢ) (x : Fin g → B)
          (ι : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C],
            (B →ₐ[Rᵢ] C) →
              SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))) f),
          (∀ j, ε (x j) = 0) ∧
          (RingHom.ker ε ≤ Ideal.span (Set.range x) ⊔ RingHom.ker ε ^ 2) ∧
          (∀ c : Fin g → Rᵢ, (∑ j, c j • x j) ∈ RingHom.ker ε ^ 2 → c = 0) ∧
          (∀ (C C' : Type u) [CommRing C] [Algebra Rᵢ C] [CommRing C'] [Algebra Rᵢ C']
            (ψ : C →ₐ[Rᵢ] C') (φ : B →ₐ[Rᵢ] C),
              (ι C' (ψ.comp φ)).1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (ι C φ).1) ∧
          (∀ (C : Type u) [CommRing C] [Algebra Rᵢ C], Function.Injective (ι C)) ∧
          ((ι Rᵢ ε).1 = Spec.map (CommRingCat.ofHom (algebraMap R Rᵢ)) ≫ s) ∧
          (∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C), IsNilpotent J →
            ∀ (P : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))) f)
              (φ₀ : B →ₐ[Rᵢ] C ⧸ J),
              (ι (C ⧸ J) φ₀).1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 →
                ∃ φ : B →ₐ[Rᵢ] C, ι C φ = P) := by
  classical
  have := hf

  have H := fun p : SR => exists_chart f s hs p
  choose r W hW eW hpr hsW hstd using H

  let aR : SR → R := fun p => (Scheme.ΓSpecIso (CommRingCat.of R)).hom (r p)
  have hspan : Ideal.span (Set.range aR) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let p : SR := (⟨m, hm.isPrime⟩ : PrimeSpectrum R)
    have h1 : aR p ∈ m := hle (Ideal.subset_span ⟨p, rfl⟩)
    have h2 := hpr p
    rw [basicOpen_eq_of_affine'] at h2
    exact h2 h1

  obtain ⟨T, hT, h1T⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp hspan)
  have hTmem : ∀ i : Fin T.card, ∃ p, aR p = (T.equivFin.symm i : R) := fun i =>
    hT (T.equivFin.symm i).2
  choose π hπ using hTmem
  refine ⟨T.card, fun i => aR (π i), ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    refine Ideal.span_mono ?_ h1T
    intro t ht
    exact ⟨T.equivFin ⟨t, ht⟩, by simp [hπ]⟩
  · intro i Rᵢ _ _ _
    exact chart_package f s hs (r (π i)) (W (π i)) (hW _) (eW _) (hsW _) (hstd _) Rᵢ

end Main

end SmoothChartOfSectionP3
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Smooth_exists_formallySmooth_chart_of_section.SmoothChartOfSectionP3"

end S_AlgebraicGeometry_Smooth_exists_formallySmooth_chart_of_section
end FermatProofs
end
section
namespace FermatProofs.S_Algebra_FormallySmooth_existsUnique_algHom_apply_eq_of_isNilpotent

set_option autoImplicit false

open scoped BigOperators

universe u v w

namespace FormalCoordinatesAlongSectionP1

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

section Proj

variable (e : A →ₐ[R] R)

def proj (a : A) : A := a - algebraMap R A (e a)

theorem e_proj (a : A) : e (proj e a) = 0 := by
  simp [proj]

theorem proj_mem (a : A) : proj e a ∈ RingHom.ker e :=
  (RingHom.mem_ker).mpr (e_proj e a)

theorem proj_of_eq_zero {a : A} (ha : e a = 0) : proj e a = a := by
  simp [proj, ha]

theorem self_eq_algebraMap_add_proj (a : A) : a = algebraMap R A (e a) + proj e a := by
  simp [proj]

theorem proj_add (a b : A) : proj e (a + b) = proj e a + proj e b := by
  simp only [proj, map_add]; ring

theorem proj_smul (r : R) (a : A) : proj e (r • a) = r • proj e a := by
  simp only [proj, Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]; ring

theorem proj_algebraMap (r : R) : proj e (algebraMap R A r) = 0 := by
  simp [proj]

theorem proj_mul (a b : A) :
    proj e (a * b) = algebraMap R A (e a) * proj e b + algebraMap R A (e b) * proj e a +
      proj e a * proj e b := by
  simp only [proj, map_mul]; ring

end Proj

section Coord

variable {e : A →ₐ[R] R} {g : ℕ} {x : Fin g → A}

theorem exists_coeff (hx : ∀ i, e (x i) = 0)
    (hgen : RingHom.ker e ≤ Ideal.span (Set.range x) ⊔ RingHom.ker e ^ 2)
    {a : A} (ha : a ∈ RingHom.ker e) :
    ∃ c : Fin g → R, a - ∑ i, c i • x i ∈ RingHom.ker e ^ 2 := by
  obtain ⟨s, hs, q, hq, rfl⟩ := Submodule.mem_sup.mp (hgen ha)
  obtain ⟨d, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hs
  refine ⟨fun i => e (d i), ?_⟩
  have hrw : (∑ i, d i * x i + q) - ∑ i, e (d i) • x i = ∑ i, proj e (d i) * x i + q := by
    simp only [proj, Algebra.smul_def, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hrw]
  refine add_mem (sum_mem fun i _ => ?_) hq
  rw [pow_two]
  exact Ideal.mul_mem_mul (proj_mem e (d i)) ((RingHom.mem_ker).mpr (hx i))

theorem coeff_unique
    (hind : ∀ c : Fin g → R, (∑ i, c i • x i) ∈ RingHom.ker e ^ 2 → c = 0)
    {a : A} {c c' : Fin g → R}
    (hc : a - ∑ i, c i • x i ∈ RingHom.ker e ^ 2)
    (hc' : a - ∑ i, c' i • x i ∈ RingHom.ker e ^ 2) : c = c' := by
  have h : (∑ i, (c' - c) i • x i) ∈ RingHom.ker e ^ 2 := by
    have hsub := sub_mem hc hc'
    have hrw : (a - ∑ i, c i • x i) - (a - ∑ i, c' i • x i) = ∑ i, (c' - c) i • x i := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      ring
    rwa [hrw] at hsub
  have h0 := hind _ h
  have : c' - c = 0 := h0
  exact (sub_eq_zero.mp this).symm

variable (hx : ∀ i, e (x i) = 0)
  (hgen : RingHom.ker e ≤ Ideal.span (Set.range x) ⊔ RingHom.ker e ^ 2)
  (hind : ∀ c : Fin g → R, (∑ i, c i • x i) ∈ RingHom.ker e ^ 2 → c = 0)

noncomputable def coord (a : A) : Fin g → R :=
  (exists_coeff hx hgen (proj_mem e a)).choose

theorem coord_spec (a : A) :
    proj e a - ∑ i, coord hx hgen a i • x i ∈ RingHom.ker e ^ 2 :=
  (exists_coeff hx hgen (proj_mem e a)).choose_spec

include hind in
theorem coord_eq {a : A} {c : Fin g → R}
    (h : proj e a - ∑ i, c i • x i ∈ RingHom.ker e ^ 2) : coord hx hgen a = c :=
  coeff_unique hind (coord_spec hx hgen a) h

include hind in
theorem coord_add (a b : A) : coord hx hgen (a + b) = coord hx hgen a + coord hx hgen b := by
  apply coord_eq hx hgen hind
  have hrw : proj e (a + b) - ∑ i, (coord hx hgen a + coord hx hgen b) i • x i =
      (proj e a - ∑ i, coord hx hgen a i • x i) + (proj e b - ∑ i, coord hx hgen b i • x i) := by
    simp only [proj_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    ring
  rw [hrw]
  exact add_mem (coord_spec hx hgen a) (coord_spec hx hgen b)

include hind in
theorem coord_smul (r : R) (a : A) : coord hx hgen (r • a) = r • coord hx hgen a := by
  apply coord_eq hx hgen hind
  have hrw : proj e (r • a) - ∑ i, (r • coord hx hgen a) i • x i =
      r • (proj e a - ∑ i, coord hx hgen a i • x i) := by
    simp only [proj_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub, Finset.smul_sum]
  rw [hrw]
  exact Submodule.smul_of_tower_mem _ r (coord_spec hx hgen a)

include hind in
theorem coord_algebraMap (r : R) : coord hx hgen (algebraMap R A r) = 0 := by
  apply coord_eq hx hgen hind
  simp [proj_algebraMap]

include hind in
theorem coord_x (j : Fin g) : coord hx hgen (x j) = Pi.single j 1 := by
  apply coord_eq hx hgen hind
  have hrw : proj e (x j) - ∑ i, (Pi.single j (1 : R) : Fin g → R) i • x i = 0 := by
    rw [proj_of_eq_zero e (hx j)]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [hrw]
  exact zero_mem _

include hind in

theorem coord_mul (a b : A) :
    coord hx hgen (a * b) = e a • coord hx hgen b + e b • coord hx hgen a := by
  apply coord_eq hx hgen hind
  have hrw : proj e (a * b) - ∑ i, (e a • coord hx hgen b + e b • coord hx hgen a) i • x i =
      algebraMap R A (e a) * (proj e b - ∑ i, coord hx hgen b i • x i) +
        algebraMap R A (e b) * (proj e a - ∑ i, coord hx hgen a i • x i) +
        proj e a * proj e b := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
    simp only [proj_mul, Algebra.smul_def, map_mul, mul_sub, Finset.mul_sum]
    ring_nf
  rw [hrw]
  refine add_mem (add_mem (Ideal.mul_mem_left _ _ (coord_spec hx hgen b))
    (Ideal.mul_mem_left _ _ (coord_spec hx hgen a))) ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul (proj_mem e a) (proj_mem e b)

theorem decomp (a : A) :
    a = algebraMap R A (e a) + ∑ i, coord hx hgen a i • x i +
      (proj e a - ∑ i, coord hx hgen a i • x i) := by
  simp only [proj]; ring

end Coord

section Uniqueness

variable {e : A →ₐ[R] R} {g : ℕ} {x : Fin g → A}
  (hx : ∀ i, e (x i) = 0)
  (hgen : RingHom.ker e ≤ Ideal.span (Set.range x) ⊔ RingHom.ker e ^ 2)
  {C : Type w} [CommRing C] [Algebra R C] (J : Ideal C)
  {φ φ' : A →ₐ[R] C}
  (hφ : ∀ a : A, e a = 0 → φ a ∈ J) (hφ' : ∀ a : A, e a = 0 → φ' a ∈ J)
  (hxφ : ∀ i, φ (x i) = φ' (x i))

include hx hgen hφ hφ' hxφ in

theorem sub_mem_pow : ∀ k : ℕ, 1 ≤ k → ∀ a : A, φ a - φ' a ∈ J ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro a
    rw [pow_one, self_eq_algebraMap_add_proj e a]
    simp only [map_add, AlgHom.commutes, add_sub_add_left_eq_sub]
    exact sub_mem (hφ _ (e_proj e a)) (hφ' _ (e_proj e a))
  | succ k hk ih =>
    intro a

    have hI2 : ∀ q ∈ RingHom.ker e ^ 2, φ q - φ' q ∈ J ^ (k + 1) := by
      intro q hq
      rw [pow_two] at hq
      refine Submodule.mul_induction_on hq (fun m hm n hn => ?_) (fun y z hy hz => ?_)
      · have hrw : φ (m * n) - φ' (m * n) = φ m * (φ n - φ' n) + (φ m - φ' m) * φ' n := by
          simp only [map_mul]; ring
        rw [hrw]
        refine add_mem ?_ ?_
        · rw [pow_succ']
          exact Ideal.mul_mem_mul (hφ m ((RingHom.mem_ker).mp hm)) (ih n)
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih m) (hφ' n ((RingHom.mem_ker).mp hn))
      · have hrw : φ (y + z) - φ' (y + z) = (φ y - φ' y) + (φ z - φ' z) := by
          simp only [map_add]; ring
        rw [hrw]
        exact add_mem hy hz

    have hdec := decomp hx hgen a
    set q := proj e a - ∑ i, coord hx hgen a i • x i with hq
    have hqmem : q ∈ RingHom.ker e ^ 2 := coord_spec hx hgen a
    have hrw : φ a - φ' a = φ q - φ' q := by
      conv_lhs => rw [hdec]
      simp only [map_add, map_sum, map_smul, AlgHom.commutes, hxφ]
      ring
    rw [hrw]
    exact hI2 q hqmem

include hx hgen hφ hφ' hxφ in
theorem eq_of_isNilpotent (hJ : IsNilpotent J) : φ = φ' := by
  obtain ⟨N, hN⟩ := hJ
  have hN1 : J ^ (N + 1) = ⊥ := by rw [pow_succ, hN, zero_mul]; rfl
  ext a
  have h := sub_mem_pow hx hgen J hφ hφ' hxφ (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) a
  rw [hN1, Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

end Uniqueness

section Existence

variable {e : A →ₐ[R] R} {g : ℕ} {x : Fin g → A}
  (hx : ∀ i, e (x i) = 0)
  (hgen : RingHom.ker e ≤ Ideal.span (Set.range x) ⊔ RingHom.ker e ^ 2)
  (hind : ∀ c : Fin g → R, (∑ i, c i • x i) ∈ RingHom.ker e ^ 2 → c = 0)

include hx hgen hind in

theorem exists_of_pow_eq_bot [Algebra.FormallySmooth R A] :
    ∀ k : ℕ, 1 ≤ k → ∀ (C : Type w) [CommRing C] [Algebra R C] (J : Ideal C), J ^ k = ⊥ →
      ∀ c : Fin g → C, (∀ i, c i ∈ J) →
        ∃ φ : A →ₐ[R] C, (∀ a : A, e a = 0 → φ a ∈ J) ∧ ∀ i, φ (x i) = c i := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro C _ _ J hJ c hc
    rw [pow_one] at hJ
    refine ⟨(Algebra.ofId R C).comp e, fun a ha => by simp [ha], fun i => ?_⟩
    have hci : c i = 0 := by simpa [hJ] using hc i
    simp [hx i, hci]
  | succ k hk ih =>
    intro C _ _ J hJ c hc
    have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk

    obtain ⟨φk, hφkI, hφkx⟩ := ih (C ⧸ J ^ k) (J.map (Ideal.Quotient.mk (J ^ k)))
      (by rw [← Ideal.map_pow, Ideal.map_quotient_self])
      (fun i => Ideal.Quotient.mk (J ^ k) (c i)) (fun i => Ideal.mem_map_of_mem _ (hc i))

    have hJk_le : J ^ k ≤ J := Ideal.pow_le_self hk0
    have hJJk : J * J ^ k = ⊥ := by rw [← pow_succ', hJ]
    have hJkJk : J ^ k * J ^ k = ⊥ :=
      le_bot_iff.mp ((Ideal.mul_mono_left hJk_le).trans hJJk.le)
    have hnil : IsNilpotent (J ^ k) := ⟨2, by rw [pow_two, hJkJk]; rfl⟩

    let Ψ : A →ₐ[R] C := Algebra.FormallySmooth.lift (J ^ k) hnil φk
    have hΨ : ∀ a, Ideal.Quotient.mk (J ^ k) (Ψ a) = φk a :=
      fun a => Algebra.FormallySmooth.mk_lift _ _ _ a
    have hΨI : ∀ a : A, e a = 0 → Ψ a ∈ J := by
      intro a ha
      have h := hφkI a ha
      rw [← hΨ, Ideal.mem_quotient_iff_mem_sup] at h
      simpa [sup_eq_left.mpr hJk_le] using h
    have hΨproj : ∀ a : A, Ψ a - algebraMap R C (e a) ∈ J := by
      intro a
      have h := hΨI (proj e a) (e_proj e a)
      simpa [proj, map_sub, AlgHom.commutes] using h

    let err : Fin g → C := fun i => Ψ (x i) - c i
    have herr : ∀ i, err i ∈ J ^ k := fun i =>
      Ideal.Quotient.eq_zero_iff_mem.mp (by simp only [err, map_sub, hΨ, hφkx, sub_self])

    let D : A → C := fun a => -∑ i, algebraMap R C (coord hx hgen a i) * err i
    have hD_mem : ∀ a, D a ∈ J ^ k := fun a =>
      neg_mem (sum_mem fun i _ => Ideal.mul_mem_left _ _ (herr i))
    have hD_add : ∀ a b, D (a + b) = D a + D b := by
      intro a b
      simp only [D, coord_add hx hgen hind, Pi.add_apply, map_add, add_mul,
        Finset.sum_add_distrib, neg_add]
    have hD_mul : ∀ a b, D (a * b) = algebraMap R C (e a) * D b + algebraMap R C (e b) * D a := by
      intro a b
      simp only [D, coord_mul hx hgen hind, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
        map_mul, add_mul, Finset.sum_add_distrib, neg_add, Finset.mul_sum, mul_assoc, mul_neg]
    have hD_algebraMap : ∀ r : R, D (algebraMap R A r) = 0 := by
      intro r
      simp only [D, coord_algebraMap hx hgen hind, Pi.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero, neg_zero]
    have hD_x : ∀ j, D (x j) = -err j := by
      intro j
      simp only [D, coord_x hx hgen hind, Pi.single_apply]
      simp [Finset.sum_ite_eq']

    have hvan1 : ∀ a b, (Ψ a - algebraMap R C (e a)) * D b = 0 := fun a b =>
      (Submodule.mem_bot C).mp (hJJk ▸ Ideal.mul_mem_mul (hΨproj a) (hD_mem b))
    have hvan2 : ∀ a b, D a * D b = 0 := fun a b =>
      (Submodule.mem_bot C).mp (hJkJk ▸ Ideal.mul_mem_mul (hD_mem a) (hD_mem b))

    let Φ : A →ₐ[R] C :=
      { toFun := fun a => Ψ a + D a
        map_one' := by
          have h1 : D 1 = 0 := by simpa using hD_algebraMap 1
          simp [h1]
        map_mul' := by
          intro a b
          simp only [map_mul, hD_mul]
          linear_combination -(hvan1 a b) - hvan1 b a - hvan2 a b
        map_zero' := by
          have h0 : D 0 = 0 := by simpa using hD_algebraMap 0
          simp [h0]
        map_add' := by
          intro a b
          simp only [map_add, hD_add]; ring
        commutes' := by
          intro r
          simp only [AlgHom.commutes, hD_algebraMap, add_zero] }
    refine ⟨Φ, fun a ha => add_mem (hΨI a ha) (hJk_le (hD_mem a)), fun j => ?_⟩
    show Ψ (x j) + D (x j) = c j
    rw [hD_x]
    simp [err]

include hx hgen hind in
theorem exists_of_isNilpotent [Algebra.FormallySmooth R A]
    {C : Type w} [CommRing C] [Algebra R C] (J : Ideal C) (hJ : IsNilpotent J)
    (c : Fin g → C) (hc : ∀ i, c i ∈ J) :
    ∃ φ : A →ₐ[R] C, (∀ a : A, e a = 0 → φ a ∈ J) ∧ ∀ i, φ (x i) = c i := by
  obtain ⟨N, hN⟩ := hJ
  have hN1 : J ^ (N + 1) = ⊥ := by rw [pow_succ, hN, zero_mul]; rfl
  exact exists_of_pow_eq_bot hx hgen hind (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) C J hN1 c hc

end Existence

end FormalCoordinatesAlongSectionP1

open FormalCoordinatesAlongSectionP1 in
theorem _root_.Algebra.FormallySmooth.existsUnique_algHom_apply_eq_of_isNilpotent
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallySmooth R A]
    (e : A →ₐ[R] R) {g : ℕ} (x : Fin g → A) (hx : ∀ i, e (x i) = 0)
    (hgen : RingHom.ker e ≤ Ideal.span (Set.range x) ⊔ RingHom.ker e ^ 2)
    (hind : ∀ c : Fin g → R, (∑ i, c i • x i) ∈ RingHom.ker e ^ 2 → c = 0)
    {C : Type w} [CommRing C] [Algebra R C] (J : Ideal C) (hJ : IsNilpotent J)
    (c : Fin g → C) (hc : ∀ i, c i ∈ J) :
    ∃! φ : A →ₐ[R] C, (∀ a : A, e a = 0 → φ a ∈ J) ∧ ∀ i, φ (x i) = c i := by
  obtain ⟨φ, hφI, hφx⟩ := exists_of_isNilpotent hx hgen hind J hJ c hc
  refine ⟨φ, ⟨hφI, hφx⟩, fun φ' hφ' => ?_⟩
  exact (eq_of_isNilpotent hx hgen J hφI hφ'.1 (fun i => (hφx i).trans (hφ'.2 i).symm) hJ).symm
end S_Algebra_FormallySmooth_existsUnique_algHom_apply_eq_of_isNilpotent
end FermatProofs
end
section
namespace FermatProofs.S_MvPowerSeries_existsUnique_apply_eq_adicEval_of_natural_of_isNilpotent

set_option autoImplicit false

noncomputable section

open MvPowerSeries

universe u v w z

namespace MvFormalGroup
p2m_export "MvFormalGroup" "map mk adicEval adicEval_coe coe_adicEvalAlgHom map_adicEval"
namespace NilAdicEval
p2m_open "MvFormalGroup"

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [Algebra R C] {σ : Type w}

end MvFormalGroup.NilAdicEval

namespace NilYoneda

end NilYoneda

namespace NilYoneda

variable {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

end NilYoneda

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.NilYoneda (TestRing apply_eq_adicEval_series eq_series_of_forall_variableClass isNilpotent_testIdeal series testIdeal variableClass_mem_testIdeal xbar)
open NilYoneda in
theorem _root_.MvPowerSeries.existsUnique_apply_eq_adicEval_of_natural_of_isNilpotent
    {R : Type u} [CommRing R] {σ : Type} [Finite σ]
    (t : ∀ (C : Type u) [CommRing C] [Algebra R C], Ideal C → (σ → C) → C)
    (ht_nat : ∀ (C C' : Type u) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C']
      (J : Ideal C) (J' : Ideal C'), IsNilpotent J → IsNilpotent J' →
      ∀ φ : C →ₐ[R] C', (∀ s ∈ J, φ s ∈ J') →
        ∀ x : σ → C, (∀ s, x s ∈ J) → t C' J' (φ ∘ x) = φ (t C J x)) :
    ∃! f : MvPowerSeries σ R,
      ∀ (C : Type u) [CommRing C] [Algebra R C] (J : Ideal C), IsNilpotent J →
        ∀ x : σ → C, (∀ s, x s ∈ J) → t C J x = MvFormalGroup.adicEval J x f := by
  classical
  have := Fintype.ofFinite σ
  refine ⟨series t, fun C _ _ J hJ x hx => apply_eq_adicEval_series t ht_nat C J hJ x hx, ?_⟩
  intro f' hf'
  exact eq_series_of_forall_variableClass t ht_nat f' fun N =>
    hf' (TestRing R σ N) (testIdeal R σ N) (isNilpotent_testIdeal N) (xbar R σ N) (variableClass_mem_testIdeal N)

end
end S_MvPowerSeries_existsUnique_apply_eq_adicEval_of_natural_of_isNilpotent
end FermatProofs
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM
open MvPowerSeries

universe u

noncomputable section

namespace KernelOfReduction

namespace NilEval

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [Algebra R C] {σ : Type}

theorem isNilpotent_of_mem {J : Ideal C} (hJ : IsNilpotent J) {a : C} (ha : a ∈ J) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := hJ
  refine ⟨n, ?_⟩
  have := Ideal.pow_mem_pow ha n
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  exact this

theorem isNilpotent_of_le {I J : Ideal C} (hJ : IsNilpotent J) (h : I ≤ J) : IsNilpotent I := by
  obtain ⟨n, hn⟩ := hJ
  refine ⟨n, ?_⟩
  rw [Ideal.zero_eq_bot, ← le_bot_iff, ← Ideal.zero_eq_bot, ← hn]
  exact Ideal.pow_right_mono h n

theorem isNilpotent_span {ι : Type} [Finite ι] {c : ι → C} (hc : ∀ j, IsNilpotent (c j)) :
    IsNilpotent (Ideal.span (Set.range c)) := by
  have hfg : (Ideal.span (Set.range c)).FG :=
    ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  rw [Ideal.FG.isNilpotent_iff_le_nilradical hfg, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact hc j

theorem isNilpotent_sup {I J : Ideal C} (hI : IsNilpotent I) (hJ : IsNilpotent J) : IsNilpotent (I ⊔ J) :=
  Commute.isNilpotent_add (Commute.all _ _) hI hJ

theorem isNilpotent_map {C' : Type u} [CommRing C'] [Algebra R C'] (ψ : C →ₐ[R] C') {J : Ideal C}
    (hJ : IsNilpotent J) : IsNilpotent (J.map ψ) := by
  obtain ⟨n, hn⟩ := hJ
  refine ⟨n, ?_⟩
  rw [← Ideal.map_pow, hn]
  exact Ideal.map_bot

theorem prod_pow_eq_zero_of_le_degree (J₀ : Ideal C) {N : ℕ} (hN : J₀ ^ N = ⊥) {x : σ → C}
    (hx : ∀ s, x s ∈ J₀) (d : σ →₀ ℕ) (hd : N ≤ d.degree) :
    (d.prod fun s e => x s ^ e) = 0 := by
  have hmem : (d.prod fun s e => x s ^ e) ∈ J₀ ^ d.degree := by
    rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun s _ => Ideal.pow_mem_pow (hx s) _
  have hle : J₀ ^ d.degree ≤ J₀ ^ N := Ideal.pow_le_pow_right hd
  have := hle hmem
  rwa [hN, Submodule.mem_bot] at this

open FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.MvFormalGroup.NilAdicEval (isAdicComplete_of_isNilpotent)
theorem adicEval_eq_sum [Finite σ] (J : Ideal C) (hJ : IsNilpotent J) (J₀ : Ideal C) {N : ℕ} (hN : J₀ ^ N = ⊥)
    {x : σ → C} (hx : ∀ s, x s ∈ J₀) (f : MvPowerSeries σ R) (D : Finset (σ →₀ ℕ))
    (hD : ∀ d, d ∉ D → N ≤ d.degree) :
    MvFormalGroup.adicEval J x f = ∑ d ∈ D, algebraMap R C (coeff d f) * d.prod fun s e => x s ^ e := by
  let : UniformSpace R := ⊥
  let : WithIdeal C := ⟨J⟩
  have hc : IsAdicComplete J C := isAdicComplete_of_isNilpotent J hJ
  have : CompleteSpace C := ((IsAdic.isAdicComplete_iff (show IsAdic J from rfl)).mp hc).1
  have : T2Space C := ((IsAdic.isAdicComplete_iff (show IsAdic J from rfl)).mp hc).2
  have hφ : Continuous (algebraMap R C) := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval x := by
    refine ⟨fun s => ?_, ?_⟩
    · apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      have h0 : x s ^ n = 0 := by
        have hmem : x s ^ n ∈ J₀ ^ n := Ideal.pow_mem_pow (hx s) n
        have := (Ideal.pow_le_pow_right hn) hmem
        rwa [hN, Submodule.mem_bot] at this
      exact h0
    · rw [Filter.cofinite_eq_bot]
      exact Filter.tendsto_bot
  have h1 := MvPowerSeries.hasSum_eval₂ hφ ha f
  have h2 : HasSum (fun d : σ →₀ ℕ => algebraMap R C (coeff d f) * d.prod fun s e => x s ^ e)
      (∑ d ∈ D, algebraMap R C (coeff d f) * d.prod fun s e => x s ^ e) := by
    apply hasSum_sum_of_ne_finset_zero
    intro d hd'
    rw [prod_pow_eq_zero_of_le_degree J₀ hN hx d (hD d hd'), mul_zero]
  exact h1.unique h2

theorem le_degree_of_not_mem_Iic [Fintype σ] [DecidableEq σ] (N : ℕ) (d : σ →₀ ℕ)
    (hd : d ∉ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => N)) : N ≤ d.degree := by
  classical
  rw [Finset.mem_Iic] at hd
  have : ∃ s, N < d s := by
    by_contra h
    push Not at h
    exact hd fun s => by simpa using h s
  obtain ⟨s, hs⟩ := this
  calc N ≤ d s := hs.le
    _ ≤ d.degree := by
        rw [Finsupp.degree_apply]
        by_cases hs0 : s ∈ d.support
        · exact Finset.single_le_sum (fun i _ => Nat.zero_le _) hs0
        · rw [Finsupp.notMem_support_iff.mp hs0]; exact Nat.zero_le _

theorem adicEval_congr [Finite σ] (J J' : Ideal C) (hJ : IsNilpotent J) (hJ' : IsNilpotent J')
    {x : σ → C} (hx : ∀ s, IsNilpotent (x s)) (f : MvPowerSeries σ R) :
    MvFormalGroup.adicEval J x f = MvFormalGroup.adicEval J' x f := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨N, hN⟩ := isNilpotent_span hx
  replace hN : Ideal.span (Set.range x) ^ N = ⊥ := hN
  have hx0 : ∀ s, x s ∈ Ideal.span (Set.range x) := fun s => Ideal.subset_span ⟨s, rfl⟩
  rw [adicEval_eq_sum J hJ _ hN hx0 f _ (le_degree_of_not_mem_Iic N),
    adicEval_eq_sum J' hJ' _ hN hx0 f _ (le_degree_of_not_mem_Iic N)]

theorem map_adicEval [Finite σ] {C' : Type u} [CommRing C'] [Algebra R C'] (J : Ideal C) (J' : Ideal C')
    (hJ : IsNilpotent J) (hJ' : IsNilpotent J') (φ : C →ₐ[R] C') {x : σ → C} (hx : ∀ s, x s ∈ J)
    (hx' : ∀ s, φ (x s) ∈ J') (f : MvPowerSeries σ R) :
    φ (MvFormalGroup.adicEval J x f) = MvFormalGroup.adicEval J' (fun s => φ (x s)) f := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨N, hN⟩ := hJ
  obtain ⟨N', hN'⟩ := hJ'
  have hM : J ^ max N N' = ⊥ := by
    rw [show max N N' = N + (max N N' - N) by omega, pow_add, hN, zero_mul]; rfl
  have hM' : J' ^ max N N' = ⊥ := by
    rw [show max N N' = N' + (max N N' - N') by omega, pow_add, hN', zero_mul]; rfl
  rw [adicEval_eq_sum J ⟨N, hN⟩ J hM hx f _ (le_degree_of_not_mem_Iic (max N N')),
    adicEval_eq_sum J' ⟨N', hN'⟩ J' hM' hx' f _ (le_degree_of_not_mem_Iic (max N N'))]
  simp only [map_sum, map_mul, AlgHom.commutes, Finsupp.prod, map_prod, map_pow]

end NilEval

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

abbrev tC (Rᵢ : Type u) [CommRing Rᵢ] [Algebra R Rᵢ] (C : Type u) [CommRing C] [Algebra Rᵢ C] :
    Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))

namespace GroupLawPointFunctoriality

variable {Rᵢ : Type u} [CommRing Rᵢ] [Algebra R Rᵢ]
  {C : Type u} [CommRing C] [Algebra Rᵢ C] {C' : Type u} [CommRing C'] [Algebra Rᵢ C']

theorem specStructureMap_eq_comp : tC (R := R) Rᵢ C =
    Spec.map (CommRingCat.ofHom (algebraMap Rᵢ C)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R Rᵢ)) := by
  show Spec.map _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem tC_comp (ψ : C →ₐ[Rᵢ] C') :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ tC (R := R) Rᵢ C = tC (R := R) Rᵢ C' := by
  have h : ψ.toRingHom.comp ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)) =
      (algebraMap Rᵢ C').comp (algebraMap R Rᵢ) :=
    RingHom.ext fun r => ψ.commutes _
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

def pb (ψ : C →ₐ[Rᵢ] C') (P : SchemeHomOver (tC Rᵢ C) f) : SchemeHomOver (tC Rᵢ C') f :=
  GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (tC_comp ψ) P

@[scoped simp] theorem pointMap_val (ψ : C →ₐ[Rᵢ] C') (P : SchemeHomOver (tC Rᵢ C) f) :
    (pb ψ P).1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ P.1 := rfl

theorem pb_mul (L : RelativeGroupLaw R f) (ψ : C →ₐ[Rᵢ] C') (P Q : SchemeHomOver (tC Rᵢ C) f) :
    pb ψ (L.mul (tC Rᵢ C) P Q) = L.mul (tC Rᵢ C') (pb ψ P) (pb ψ Q) :=
  L.mul_natural _ _ _ _ P Q

theorem pointMap_pushPt (ψ : C →ₐ[Rᵢ] C') (u : A ⟶ A) (hu : u ≫ f = f) (P : SchemeHomOver (tC Rᵢ C) f) :
    pb ψ (pushPt u hu P) = pushPt u hu (pb ψ P) :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem pushPt_one (L : RelativeGroupLaw R f) (u : A ⟶ A) (hu : u ≫ f = f)
    (hadd : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
      pushPt u hu (L.mul t P Q) = L.mul t (pushPt u hu P) (pushPt u hu Q))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) : pushPt u hu (L.one t) = L.one t := by
  have h : pushPt u hu (L.one t) = L.mul t (pushPt u hu (L.one t)) (pushPt u hu (L.one t)) := by
    conv_lhs => rw [← L.one_mul t (L.one t)]
    exact hadd t _ _
  calc pushPt u hu (L.one t)
      = L.mul t (L.one t) (pushPt u hu (L.one t)) := (L.one_mul t _).symm
    _ = L.mul t (L.mul t (L.inv t (pushPt u hu (L.one t))) (pushPt u hu (L.one t)))
          (pushPt u hu (L.one t)) := by rw [L.inv_mul_cancel]
    _ = L.mul t (L.inv t (pushPt u hu (L.one t)))
          (L.mul t (pushPt u hu (L.one t)) (pushPt u hu (L.one t))) := by rw [L.mul_assoc]
    _ = L.mul t (L.inv t (pushPt u hu (L.one t))) (pushPt u hu (L.one t)) := by rw [← h]
    _ = L.one t := L.inv_mul_cancel t _

end GroupLawPointFunctoriality
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.GroupLawPointFunctoriality"

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_image_of_homomorphism_of_flat.GoodReductionJacobian.RelativeGroupLaw.FlatImage (oneMor)
structure Chart (L : RelativeGroupLaw R f) (Rᵢ : Type u) [CommRing Rᵢ] [Algebra R Rᵢ] where

  g : ℕ

  B : Type u
  [instCommRing : CommRing B]
  [instAlgebra : Algebra Rᵢ B]
  [instFormallySmooth : Algebra.FormallySmooth Rᵢ B]

  ε : B →ₐ[Rᵢ] Rᵢ

  x : Fin g → B

  ι : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C], (B →ₐ[Rᵢ] C) → SchemeHomOver (tC Rᵢ C) f
  hx : ∀ j, ε (x j) = 0
  hgen : RingHom.ker ε ≤ Ideal.span (Set.range x) ⊔ RingHom.ker ε ^ 2
  hind : ∀ c : Fin g → Rᵢ, (∑ j, c j • x j) ∈ RingHom.ker ε ^ 2 → c = 0
  hnat : ∀ (C C' : Type u) [CommRing C] [Algebra Rᵢ C] [CommRing C'] [Algebra Rᵢ C']
    (ψ : C →ₐ[Rᵢ] C') (φ : B →ₐ[Rᵢ] C),
    (ι C' (ψ.comp φ)).1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (ι C φ).1
  hinj : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C], Function.Injective (ι C)
  hε : (ι Rᵢ ε).1 = Spec.map (CommRingCat.ofHom (algebraMap R Rᵢ)) ≫ oneMor L
  hinv : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C), IsNilpotent J →
    ∀ (P : SchemeHomOver (tC Rᵢ C) f) (φ₀ : B →ₐ[Rᵢ] C ⧸ J),
      (ι (C ⧸ J) φ₀).1 = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 →
        ∃ φ : B →ₐ[Rᵢ] C, ι C φ = P

attribute [scoped instance] Chart.instCommRing Chart.instAlgebra Chart.instFormallySmooth

namespace Chart

variable {L : RelativeGroupLaw R f} {Rᵢ : Type u} [CommRing Rᵢ] [Algebra R Rᵢ] (K : Chart L Rᵢ)
variable {C : Type u} [CommRing C] [Algebra Rᵢ C] {C' : Type u} [CommRing C'] [Algebra Rᵢ C']

omit [Algebra Rᵢ C] in
theorem subset_span_range (c : Fin K.g → C) (j : Fin K.g) : c j ∈ Ideal.span (Set.range c) :=
  Ideal.subset_span ⟨j, rfl⟩

open Classical in

def Φ (c : Fin K.g → C) : K.B →ₐ[Rᵢ] C :=
  if h : IsNilpotent (Ideal.span (Set.range c)) then
    (Algebra.FormallySmooth.existsUnique_algHom_apply_eq_of_isNilpotent K.ε K.x K.hx K.hgen K.hind
      (Ideal.span (Set.range c)) h c (K.subset_span_range c)).exists.choose
  else (Algebra.ofId Rᵢ C).comp K.ε

theorem Φ_spec {c : Fin K.g → C} (h : IsNilpotent (Ideal.span (Set.range c))) :
    (∀ a : K.B, K.ε a = 0 → K.Φ c a ∈ Ideal.span (Set.range c)) ∧ ∀ j, K.Φ c (K.x j) = c j := by
  rw [Φ, dite_eq_left h]
  exact (Algebra.FormallySmooth.existsUnique_algHom_apply_eq_of_isNilpotent K.ε K.x K.hx K.hgen K.hind
    (Ideal.span (Set.range c)) h c (K.subset_span_range c)).exists.choose_spec

theorem Φ_unique {c : Fin K.g → C} {J : Ideal C} (hJ : IsNilpotent J) (hcJ : ∀ j, c j ∈ J)
    (ψ : K.B →ₐ[Rᵢ] C) (h1 : ∀ a : K.B, K.ε a = 0 → ψ a ∈ J) (h2 : ∀ j, ψ (K.x j) = c j) : ψ = K.Φ c := by
  have hle : Ideal.span (Set.range c) ≤ J := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hcJ j)
  have hc : IsNilpotent (Ideal.span (Set.range c)) := NilEval.isNilpotent_of_le hJ hle
  obtain ⟨hΦ1, hΦ2⟩ := K.Φ_spec hc
  exact (Algebra.FormallySmooth.existsUnique_algHom_apply_eq_of_isNilpotent K.ε K.x K.hx K.hgen K.hind
    J hJ c hcJ).unique ⟨h1, h2⟩ ⟨fun a ha => hle (hΦ1 a ha), hΦ2⟩

theorem Φ_apply_x {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (j : Fin K.g) : K.Φ c (K.x j) = c j :=
  (K.Φ_spec (NilEval.isNilpotent_span hc)).2 j

theorem Φ_mem {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) {a : K.B} (ha : K.ε a = 0) :
    K.Φ c a ∈ Ideal.span (Set.range c) :=
  (K.Φ_spec (NilEval.isNilpotent_span hc)).1 a ha

theorem Φ_zero : K.Φ (0 : Fin K.g → C) = (Algebra.ofId Rᵢ C).comp K.ε := by
  symm
  refine K.Φ_unique (J := ⊥) ⟨1, by simp⟩ (fun _ => Submodule.zero_mem _) _ ?_ ?_
  · intro a ha
    simp [ha]
  · intro j
    simp [K.hx j]

theorem Φ_comp (ψ : C →ₐ[Rᵢ] C') {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) :
    K.Φ (ψ ∘ c) = ψ.comp (K.Φ c) := by
  symm
  refine K.Φ_unique (J := (Ideal.span (Set.range c)).map ψ)
    (NilEval.isNilpotent_map ψ (NilEval.isNilpotent_span hc))
    (fun j => Ideal.mem_map_of_mem _ (K.subset_span_range c j)) _ ?_ ?_
  · intro a ha
    exact Ideal.mem_map_of_mem _ (K.Φ_mem hc ha)
  · intro j
    show ψ (K.Φ c (K.x j)) = ψ (c j)
    rw [K.Φ_apply_x hc]

def χ (C : Type u) [CommRing C] [Algebra Rᵢ C] (c : Fin K.g → C) : SchemeHomOver (tC Rᵢ C) f :=
  K.ι C (K.Φ c)

theorem χ_injective {c c' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (hc' : ∀ j, IsNilpotent (c' j))
    (h : K.χ C c = K.χ C c') : c = c' := by
  have hΦ : K.Φ c = K.Φ c' := K.hinj C h
  funext j
  rw [← K.Φ_apply_x hc j, ← K.Φ_apply_x hc' j, hΦ]

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_image_of_homomorphism_of_flat.GoodReductionJacobian.RelativeGroupLaw.FlatImage (one_eq_comp_oneMor)
theorem χ_zero : K.χ C (0 : Fin K.g → C) = L.one (tC Rᵢ C) := by
  apply Subtype.ext
  rw [one_eq_comp_oneMor]
  show (K.ι C (K.Φ 0)).1 = _
  rw [K.Φ_zero, K.hnat Rᵢ C (Algebra.ofId Rᵢ C) K.ε, K.hε, GroupLawPointFunctoriality.specStructureMap_eq_comp, Category.assoc]
  rfl

theorem χ_comp_coe (ψ : C →ₐ[Rᵢ] C') {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) :
    (K.χ C' (ψ ∘ c)).1 = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (K.χ C c).1 := by
  show (K.ι C' (K.Φ (ψ ∘ c))).1 = _
  rw [K.Φ_comp ψ hc]
  exact K.hnat C C' ψ (K.Φ c)

theorem χ_comp (ψ : C →ₐ[Rᵢ] C') {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) :
    K.χ C' (ψ ∘ c) = GroupLawPointFunctoriality.pb ψ (K.χ C c) :=
  Subtype.ext (K.χ_comp_coe ψ hc)

theorem pointMap_mk_chart_eq_one_iff {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (J : Ideal C) :
    GroupLawPointFunctoriality.pb (Ideal.Quotient.mkₐ Rᵢ J) (K.χ C c) = L.one (tC Rᵢ (C ⧸ J)) ↔ ∀ j, c j ∈ J := by
  rw [← K.χ_comp _ hc, ← K.χ_zero]
  constructor
  · intro h j
    have := congrFun (K.χ_injective (fun j => (hc j).map (Ideal.Quotient.mkₐ Rᵢ J))
      (fun _ => IsNilpotent.zero) h) j
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · intro h
    have : (⇑(Ideal.Quotient.mkₐ Rᵢ J)) ∘ c = 0 :=
      funext fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (h j)
    rw [this]

theorem exists_chart_eq_of_reduction_eq_one {J : Ideal C} (hJ : IsNilpotent J) (P : SchemeHomOver (tC Rᵢ C) f)
    (hP : GroupLawPointFunctoriality.pb (Ideal.Quotient.mkₐ Rᵢ J) P = L.one (tC Rᵢ (C ⧸ J))) :
    ∃ c : Fin K.g → C, (∀ j, c j ∈ J) ∧ K.χ C c = P := by
  have hone : (K.ι (C ⧸ J) ((Algebra.ofId Rᵢ (C ⧸ J)).comp K.ε)).1 =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 := by
    rw [← K.Φ_zero]
    change (K.χ (C ⧸ J) 0).1 = _
    rw [K.χ_zero, ← hP]
    rfl
  obtain ⟨φ, hφ⟩ := K.hinv C J hJ P _ hone
  have hred : (Ideal.Quotient.mkₐ Rᵢ J).comp φ = (Algebra.ofId Rᵢ (C ⧸ J)).comp K.ε := by
    apply K.hinj (C ⧸ J)
    apply Subtype.ext
    rw [K.hnat, hφ, hone]
    rfl
  have hφJ : ∀ a : K.B, K.ε a = 0 → φ a ∈ J := by
    intro a ha
    have h := DFunLike.congr_fun hred a
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ha, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  refine ⟨fun j => φ (K.x j), fun j => hφJ _ (K.hx j), ?_⟩
  have : φ = K.Φ (fun j => φ (K.x j)) := K.Φ_unique hJ (fun j => hφJ _ (K.hx j)) φ hφJ (fun _ => rfl)
  rw [χ, ← this, hφ]

open Classical in

def coord (P : SchemeHomOver (tC Rᵢ C) f) : Fin K.g → C :=
  if h : ∃ c : Fin K.g → C, (∀ j, IsNilpotent (c j)) ∧ K.χ C c = P then h.choose else 0

theorem coord_spec {P : SchemeHomOver (tC Rᵢ C) f}
    (h : ∃ c : Fin K.g → C, (∀ j, IsNilpotent (c j)) ∧ K.χ C c = P) :
    (∀ j, IsNilpotent (K.coord P j)) ∧ K.χ C (K.coord P) = P := by
  rw [coord, dite_eq_left h]
  exact h.choose_spec

def μ (C : Type u) [CommRing C] [Algebra Rᵢ C] (c c' : Fin K.g → C) : Fin K.g → C :=
  K.coord (L.mul (tC Rᵢ C) (K.χ C c) (K.χ C c'))

theorem exists_χ_eq_mul {c c' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (hc' : ∀ j, IsNilpotent (c' j)) :
    ∃ c'' : Fin K.g → C, (∀ j, IsNilpotent (c'' j)) ∧
      K.χ C c'' = L.mul (tC Rᵢ C) (K.χ C c) (K.χ C c') := by
  set J : Ideal C := Ideal.span (Set.range c) ⊔ Ideal.span (Set.range c') with hJdef
  have hJ : IsNilpotent J := NilEval.isNilpotent_sup (NilEval.isNilpotent_span hc) (NilEval.isNilpotent_span hc')
  have hcJ : ∀ j, c j ∈ J := fun j => Ideal.mem_sup_left (K.subset_span_range c j)
  have hc'J : ∀ j, c' j ∈ J := fun j => Ideal.mem_sup_right (K.subset_span_range c' j)
  have hP : GroupLawPointFunctoriality.pb (Ideal.Quotient.mkₐ Rᵢ J) (L.mul (tC Rᵢ C) (K.χ C c) (K.χ C c')) =
      L.one (tC Rᵢ (C ⧸ J)) := by
    rw [GroupLawPointFunctoriality.pb_mul, (K.pointMap_mk_chart_eq_one_iff hc J).mpr hcJ, (K.pointMap_mk_chart_eq_one_iff hc' J).mpr hc'J, L.one_mul]
  obtain ⟨c'', hc''J, h⟩ := K.exists_chart_eq_of_reduction_eq_one hJ _ hP
  exact ⟨c'', fun j => NilEval.isNilpotent_of_mem hJ (hc''J j), h⟩

theorem μ_nil {c c' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (hc' : ∀ j, IsNilpotent (c' j)) :
    ∀ j, IsNilpotent (K.μ C c c' j) :=
  (K.coord_spec (K.exists_χ_eq_mul hc hc')).1

theorem χ_μ {c c' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (hc' : ∀ j, IsNilpotent (c' j)) :
    K.χ C (K.μ C c c') = L.mul (tC Rᵢ C) (K.χ C c) (K.χ C c') :=
  (K.coord_spec (K.exists_χ_eq_mul hc hc')).2

theorem μ_mem {J : Ideal C} (hJ : IsNilpotent J) {c c' : Fin K.g → C} (hc : ∀ j, c j ∈ J)
    (hc' : ∀ j, c' j ∈ J) : ∀ j, K.μ C c c' j ∈ J := by
  have hcn : ∀ j, IsNilpotent (c j) := fun j => NilEval.isNilpotent_of_mem hJ (hc j)
  have hc'n : ∀ j, IsNilpotent (c' j) := fun j => NilEval.isNilpotent_of_mem hJ (hc' j)
  refine (K.pointMap_mk_chart_eq_one_iff (K.μ_nil hcn hc'n) J).mp ?_
  rw [K.χ_μ hcn hc'n, GroupLawPointFunctoriality.pb_mul, (K.pointMap_mk_chart_eq_one_iff hcn J).mpr hc, (K.pointMap_mk_chart_eq_one_iff hc'n J).mpr hc',
    L.one_mul]

omit [Algebra Rᵢ C] in
theorem isNilpotent_zero_tuple : ∀ j, IsNilpotent ((0 : Fin K.g → C) j) := fun _ => IsNilpotent.zero

theorem μ_zero_right {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) : K.μ C c 0 = c :=
  K.χ_injective (K.μ_nil hc K.isNilpotent_zero_tuple) hc
    (by rw [K.χ_μ hc K.isNilpotent_zero_tuple, K.χ_zero, L.mul_one])

theorem μ_zero_left {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) : K.μ C 0 c = c :=
  K.χ_injective (K.μ_nil K.isNilpotent_zero_tuple hc) hc
    (by rw [K.χ_μ K.isNilpotent_zero_tuple hc, K.χ_zero, L.one_mul])

theorem μ_assoc {c c' c'' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (hc' : ∀ j, IsNilpotent (c' j))
    (hc'' : ∀ j, IsNilpotent (c'' j)) : K.μ C (K.μ C c c') c'' = K.μ C c (K.μ C c' c'') :=
  K.χ_injective (K.μ_nil (K.μ_nil hc hc') hc'') (K.μ_nil hc (K.μ_nil hc' hc''))
    (by rw [K.χ_μ (K.μ_nil hc hc') hc'', K.χ_μ hc hc', K.χ_μ hc (K.μ_nil hc' hc''), K.χ_μ hc' hc'',
      L.mul_assoc])

theorem μ_comm (hL : L.IsCommutative) {c c' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j))
    (hc' : ∀ j, IsNilpotent (c' j)) : K.μ C c c' = K.μ C c' c :=
  K.χ_injective (K.μ_nil hc hc') (K.μ_nil hc' hc)
    (by rw [K.χ_μ hc hc', K.χ_μ hc' hc, hL.mul_comm])

theorem μ_comp (ψ : C →ₐ[Rᵢ] C') {c c' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j))
    (hc' : ∀ j, IsNilpotent (c' j)) : K.μ C' (ψ ∘ c) (ψ ∘ c') = ψ ∘ K.μ C c c' := by
  have hψc : ∀ j, IsNilpotent ((ψ ∘ c) j) := fun j => (hc j).map ψ
  have hψc' : ∀ j, IsNilpotent ((ψ ∘ c') j) := fun j => (hc' j).map ψ
  have hψμ : ∀ j, IsNilpotent ((ψ ∘ K.μ C c c') j) := fun j => (K.μ_nil hc hc' j).map ψ
  apply K.χ_injective (K.μ_nil hψc hψc') hψμ
  rw [K.χ_μ hψc hψc', K.χ_comp ψ (K.μ_nil hc hc'), K.χ_μ hc hc', GroupLawPointFunctoriality.pb_mul, ← K.χ_comp ψ hc,
    ← K.χ_comp ψ hc']

theorem exists_law (hL : L.IsCommutative) : ∃ F : MvFormalGroup K.g Rᵢ, F.IsComm ∧
    ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C), IsNilpotent J →
      ∀ x y : Fin K.g → C, (∀ j, x j ∈ J) → (∀ j, y j ∈ J) →
        ∀ i, K.μ C x y i = MvFormalGroup.adicEval J (Sum.elim x y) (F.toPowerSeries i) := by
  refine (MvFormalGroup.existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent K.g
    (fun C _ _ _ x y => K.μ C x y) ?_ ?_ ?_ ?_ ?_).exists
  · intro C _ _ J hJ x y hx hy
    exact K.μ_mem hJ hx hy
  · intro C _ _ J hJ x hx
    have hxn : ∀ j, IsNilpotent (x j) := fun j => NilEval.isNilpotent_of_mem hJ (hx j)
    exact ⟨K.μ_zero_right hxn, K.μ_zero_left hxn⟩
  · intro C _ _ J hJ x y z hx hy hz
    exact K.μ_assoc (fun j => NilEval.isNilpotent_of_mem hJ (hx j))
      (fun j => NilEval.isNilpotent_of_mem hJ (hy j)) (fun j => NilEval.isNilpotent_of_mem hJ (hz j))
  · intro C _ _ J hJ x y hx hy
    exact K.μ_comm hL (fun j => NilEval.isNilpotent_of_mem hJ (hx j))
      (fun j => NilEval.isNilpotent_of_mem hJ (hy j))
  · intro C C' _ _ _ _ J J' hJ hJ' φ hφ x y hx hy
    exact K.μ_comp φ (fun j => NilEval.isNilpotent_of_mem hJ (hx j))
      (fun j => NilEval.isNilpotent_of_mem hJ (hy j))

def F (hL : L.IsCommutative) : MvFormalGroup K.g Rᵢ := (K.exists_law hL).choose

scoped instance F_isComm (hL : L.IsCommutative) : (K.F hL).IsComm := (K.exists_law hL).choose_spec.1

theorem μ_eq_adicEval (hL : L.IsCommutative) (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C)
    (hJ : IsNilpotent J) (x y : Fin K.g → C) (hx : ∀ j, x j ∈ J) (hy : ∀ j, y j ∈ J) (i : Fin K.g) :
    K.μ C x y i = MvFormalGroup.adicEval J (Sum.elim x y) ((K.F hL).toPowerSeries i) :=
  (K.exists_law hL).choose_spec.2 C J hJ x y hx hy i

def θ (hL : L.IsCommutative) (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C) [IsAdicComplete J C]
    (p : (K.F hL).Points C J) : SchemeHomOver (tC Rᵢ C) f :=
  K.χ C p.val

omit [Algebra Rᵢ C] in
theorem val_isNilpotent {F : MvFormalGroup K.g Rᵢ} {J : Ideal C} (hJ : IsNilpotent J) (p : F.Points C J)
    (j : Fin K.g) : IsNilpotent (p.val j) := by
  obtain ⟨n, hn⟩ := p.mem_radical j
  obtain ⟨m, hm⟩ := NilEval.isNilpotent_of_mem hJ hn
  exact ⟨n * m, by rw [pow_mul]; exact hm⟩

variable (hL : L.IsCommutative)

theorem θ_injective {J : Ideal C} [IsAdicComplete J C] (hJ : IsNilpotent J) :
    Function.Injective (K.θ hL C J) := fun p q h =>
  MvFormalGroup.Points.ext (K.χ_injective (K.val_isNilpotent hJ p) (K.val_isNilpotent hJ q) h)

theorem θ_mem_iff {J : Ideal C} [IsAdicComplete J C] (hJ : IsNilpotent J) (p : (K.F hL).Points C J) :
    (∀ j, p.val j ∈ J) ↔
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ (K.θ hL C J p).1 =
        (L.one (Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk J).comp ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))))).1 := by
  rw [← K.pointMap_mk_chart_eq_one_iff (K.val_isNilpotent hJ p) J, Subtype.ext_iff]
  exact Iff.rfl

theorem mem_range_θ {J : Ideal C} [IsAdicComplete J C] (hJ : IsNilpotent J) (P : SchemeHomOver (tC Rᵢ C) f)
    (hP : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 =
      (L.one (Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk J).comp ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))))).1) :
    P ∈ Set.range (K.θ hL C J) := by
  obtain ⟨c, hcJ, hc⟩ := K.exists_chart_eq_of_reduction_eq_one hJ P (Subtype.ext hP)
  exact ⟨⟨c, fun j => Ideal.le_radical (hcJ j)⟩, hc⟩

theorem θ_add {J : Ideal C} [IsAdicComplete J C] (hJ : IsNilpotent J) (p q : (K.F hL).Points C J) :
    K.θ hL C J (p + q) = L.mul (tC Rᵢ C) (K.θ hL C J p) (K.θ hL C J q) := by
  have hp := K.val_isNilpotent hJ p
  have hq := K.val_isNilpotent hJ q
  show K.χ C (p + q).val = L.mul _ (K.χ C p.val) (K.χ C q.val)
  rw [← K.χ_μ hp hq]
  congr 1
  funext i
  rw [MvFormalGroup.Points.val_add]
  set J' : Ideal C := J ⊔ (Ideal.span (Set.range p.val) ⊔ Ideal.span (Set.range q.val)) with hJ'def
  have hJ' : IsNilpotent J' :=
    NilEval.isNilpotent_sup hJ (NilEval.isNilpotent_sup (NilEval.isNilpotent_span hp)
      (NilEval.isNilpotent_span hq))
  have hpJ' : ∀ j, p.val j ∈ J' := fun j =>
    Ideal.mem_sup_right (Ideal.mem_sup_left (K.subset_span_range p.val j))
  have hqJ' : ∀ j, q.val j ∈ J' := fun j =>
    Ideal.mem_sup_right (Ideal.mem_sup_right (K.subset_span_range q.val j))
  have hpq : ∀ s, IsNilpotent (Sum.elim p.val q.val s) := by
    rintro (j | j)
    exacts [hp j, hq j]
  rw [K.μ_eq_adicEval hL C J' hJ' p.val q.val hpJ' hqJ' i]
  exact NilEval.adicEval_congr J J' hJ hJ' hpq _

theorem θ_comp_coe {J : Ideal C} [IsAdicComplete J C] (hJ : IsNilpotent J) {J' : Ideal C'}
    [IsAdicComplete J' C'] (φ : C →ₐ[Rᵢ] C') (p : (K.F hL).Points C J) (p' : (K.F hL).Points C' J')
    (h : ∀ j, p'.val j = φ (p.val j)) :
    (K.θ hL C' J' p').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (K.θ hL C J p).1 := by
  have hp' : p'.val = φ ∘ p.val := funext h
  show (K.χ C' p'.val).1 = _ ≫ (K.χ C p.val).1
  rw [hp']
  exact K.χ_comp_coe φ (K.val_isNilpotent hJ p)

section End

variable (u : A ⟶ A) (hu : u ≫ f = f)
  (hadd : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
    pushPt u hu (L.mul t P Q) = L.mul t (pushPt u hu P) (pushPt u hu Q))

def tu (C : Type u) [CommRing C] [Algebra Rᵢ C] (c : Fin K.g → C) : Fin K.g → C :=
  K.coord (pushPt u hu (K.χ C c))

include hadd in
theorem exists_χ_eq_pushPt {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) :
    ∃ c' : Fin K.g → C, (∀ j, IsNilpotent (c' j)) ∧ K.χ C c' = pushPt u hu (K.χ C c) := by
  set J : Ideal C := Ideal.span (Set.range c) with hJdef
  have hJ : IsNilpotent J := NilEval.isNilpotent_span hc
  have hcJ : ∀ j, c j ∈ J := K.subset_span_range c
  have hP : GroupLawPointFunctoriality.pb (Ideal.Quotient.mkₐ Rᵢ J) (pushPt u hu (K.χ C c)) = L.one (tC Rᵢ (C ⧸ J)) := by
    rw [GroupLawPointFunctoriality.pointMap_pushPt, (K.pointMap_mk_chart_eq_one_iff hc J).mpr hcJ, GroupLawPointFunctoriality.pushPt_one L u hu hadd]
  obtain ⟨c', hc'J, h⟩ := K.exists_chart_eq_of_reduction_eq_one hJ _ hP
  exact ⟨c', fun j => NilEval.isNilpotent_of_mem hJ (hc'J j), h⟩

include hadd in
theorem isNilpotent_endomorphismCoord {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) : ∀ j, IsNilpotent (K.tu u hu C c j) :=
  (K.coord_spec (K.exists_χ_eq_pushPt u hu hadd hc)).1

include hadd in
theorem chart_transformedCoords_eq_pushPt {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) :
    K.χ C (K.tu u hu C c) = pushPt u hu (K.χ C c) :=
  (K.coord_spec (K.exists_χ_eq_pushPt u hu hadd hc)).2

include hadd in
theorem tu_mem {J : Ideal C} (hJ : IsNilpotent J) {c : Fin K.g → C} (hc : ∀ j, c j ∈ J) :
    ∀ j, K.tu u hu C c j ∈ J := by
  have hcn : ∀ j, IsNilpotent (c j) := fun j => NilEval.isNilpotent_of_mem hJ (hc j)
  refine (K.pointMap_mk_chart_eq_one_iff (K.isNilpotent_endomorphismCoord u hu hadd hcn) J).mp ?_
  rw [K.chart_transformedCoords_eq_pushPt u hu hadd hcn, GroupLawPointFunctoriality.pointMap_pushPt, (K.pointMap_mk_chart_eq_one_iff hcn J).mpr hc, GroupLawPointFunctoriality.pushPt_one L u hu hadd]

include hadd in
theorem endomorphismCoord_comp (ψ : C →ₐ[Rᵢ] C') {c : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) :
    K.tu u hu C' (ψ ∘ c) = ψ ∘ K.tu u hu C c := by
  have hψc : ∀ j, IsNilpotent ((ψ ∘ c) j) := fun j => (hc j).map ψ
  have hψt : ∀ j, IsNilpotent ((ψ ∘ K.tu u hu C c) j) := fun j => (K.isNilpotent_endomorphismCoord u hu hadd hc j).map ψ
  apply K.χ_injective (K.isNilpotent_endomorphismCoord u hu hadd hψc) hψt
  rw [K.chart_transformedCoords_eq_pushPt u hu hadd hψc, K.χ_comp ψ hc, K.χ_comp ψ (K.isNilpotent_endomorphismCoord u hu hadd hc), K.chart_transformedCoords_eq_pushPt u hu hadd hc,
    GroupLawPointFunctoriality.pointMap_pushPt]

include hadd in
theorem endomorphismCoord_mul {c c' : Fin K.g → C} (hc : ∀ j, IsNilpotent (c j)) (hc' : ∀ j, IsNilpotent (c' j)) :
    K.tu u hu C (K.μ C c c') = K.μ C (K.tu u hu C c) (K.tu u hu C c') := by
  apply K.χ_injective (K.isNilpotent_endomorphismCoord u hu hadd (K.μ_nil hc hc'))
    (K.μ_nil (K.isNilpotent_endomorphismCoord u hu hadd hc) (K.isNilpotent_endomorphismCoord u hu hadd hc'))
  rw [K.chart_transformedCoords_eq_pushPt u hu hadd (K.μ_nil hc hc'), K.χ_μ hc hc', hadd,
    K.χ_μ (K.isNilpotent_endomorphismCoord u hu hadd hc) (K.isNilpotent_endomorphismCoord u hu hadd hc'), K.chart_transformedCoords_eq_pushPt u hu hadd hc, K.chart_transformedCoords_eq_pushPt u hu hadd hc']

include hadd in

theorem exists_end : ∃ ρ : MvFormalGroup.End (K.F hL),
    ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C), IsNilpotent J →
      ∀ x : Fin K.g → C, (∀ j, x j ∈ J) →
        ∀ i, K.tu u hu C x i = MvFormalGroup.adicEval J x (ρ.toPowerSeries i) := by
  refine (MvFormalGroup.existsUnique_hom_apply_eq_adicEval_of_natural_of_isNilpotent (K.F hL) (K.F hL)
    (fun C _ _ _ x => K.tu u hu C x) ?_ ?_ ?_).exists
  · intro C _ _ J hJ x hx
    exact K.tu_mem u hu hadd hJ hx
  · intro C C' _ _ _ _ J J' hJ hJ' φ hφ x hx
    exact K.endomorphismCoord_comp u hu hadd φ (fun j => NilEval.isNilpotent_of_mem hJ (hx j))
  · intro C _ _ J hJ x y hx hy
    have hxn : ∀ j, IsNilpotent (x j) := fun j => NilEval.isNilpotent_of_mem hJ (hx j)
    have hyn : ∀ j, IsNilpotent (y j) := fun j => NilEval.isNilpotent_of_mem hJ (hy j)
    have e1 : (fun i => MvFormalGroup.adicEval J (Sum.elim x y) ((K.F hL).toPowerSeries i)) = K.μ C x y :=
      funext fun i => (K.μ_eq_adicEval hL C J hJ x y hx hy i).symm
    have e2 : (fun i => MvFormalGroup.adicEval J (Sum.elim (K.tu u hu C x) (K.tu u hu C y))
        ((K.F hL).toPowerSeries i)) = K.μ C (K.tu u hu C x) (K.tu u hu C y) :=
      funext fun i => (K.μ_eq_adicEval hL C J hJ _ _ (K.tu_mem u hu hadd hJ hx)
        (K.tu_mem u hu hadd hJ hy) i).symm
    show K.tu u hu C _ = _
    rw [e1, e2]
    exact K.endomorphismCoord_mul u hu hadd hxn hyn

include hadd in

theorem clause_d : ∃ ρ : MvFormalGroup.End (K.F hL),
    ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C) [IsAdicComplete J C], IsNilpotent J →
      ∀ p : (K.F hL).Points C J,
        K.θ hL C J (MvFormalGroup.Hom.evalPoints ρ p) = pushPt u hu (K.θ hL C J p) := by
  obtain ⟨ρ, hρ⟩ := K.exists_end hL u hu hadd
  refine ⟨ρ, fun C _ _ J _ hJ p => ?_⟩
  have hp := K.val_isNilpotent hJ p
  show K.χ C (MvFormalGroup.Hom.evalPoints ρ p).val = pushPt u hu (K.χ C p.val)
  rw [← K.chart_transformedCoords_eq_pushPt u hu hadd hp]
  congr 1
  funext i
  rw [MvFormalGroup.Hom.val_evalPoints]
  set J' : Ideal C := J ⊔ Ideal.span (Set.range p.val) with hJ'def
  have hJ' : IsNilpotent J' := NilEval.isNilpotent_sup hJ (NilEval.isNilpotent_span hp)
  have hpJ' : ∀ j, p.val j ∈ J' := fun j => Ideal.mem_sup_right (K.subset_span_range p.val j)
  rw [hρ C J' hJ' p.val hpJ' i]
  exact NilEval.adicEval_congr J J' hJ hJ' hp _

end End
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.GroupLawPointFunctoriality"

theorem clause_e (ρ ρ' : MvFormalGroup.End (K.F hL))
    (h : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C) [IsAdicComplete J C], IsNilpotent J →
      ∀ p : (K.F hL).Points C J,
        MvFormalGroup.Hom.evalPoints ρ p = MvFormalGroup.Hom.evalPoints ρ' p) : ρ = ρ' := by
  apply MvFormalGroup.Hom.ext
  funext i
  refine (MvPowerSeries.existsUnique_apply_eq_adicEval_of_natural_of_isNilpotent (R := Rᵢ) (σ := Fin K.g)
    (fun C _ _ J x => MvFormalGroup.adicEval J x (MvFormalGroup.Hom.toPowerSeries ρ i)) ?_).unique ?_ ?_
  · intro C C' _ _ _ _ J J' hJ hJ' φ hφ x hx
    exact (NilEval.map_adicEval J J' hJ hJ' φ hx (fun s => hφ _ (hx s)) _).symm
  · intro C _ _ J hJ x hx
    rfl
  · intro C _ _ J hJ x hx
    have := FermatProofs.S_MvFormalGroup_existsUnique_isComm_and_apply_eq_adicEval_of_natural_of_isNilpotent.MvFormalGroup.NilAdicEval.isAdicComplete_of_isNilpotent J hJ
    have := congrArg (fun q : (K.F hL).Points C J => q.val i) (h C J hJ ⟨x, fun j => Ideal.le_radical (hx j)⟩)
    exact this

end Chart
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.GroupLawPointFunctoriality FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.Chart"

end KernelOfReduction
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.GroupLawPointFunctoriality FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.Chart FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.GroupLawPointFunctoriality FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction.Chart FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth.KernelOfReduction"

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_image_of_homomorphism_of_flat.GoodReductionJacobian.RelativeGroupLaw.FlatImage (oneMor oneMor_over)
open KernelOfReduction in
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_mvFormalGroup_kernelOfReduction_of_smooth
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hL : L.IsCommutative) (hf : Smooth f) :
    ∃ (n : ℕ) (a : Fin n → R), Ideal.span (Set.range a) = ⊤ ∧
      ∀ (i : Fin n) (Rᵢ : Type u) [CommRing Rᵢ] [Algebra R Rᵢ] [IsLocalization.Away (a i) Rᵢ],
        ∃ (g : ℕ) (F : MvFormalGroup g Rᵢ)
          (θ : ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C) [IsAdicComplete J C],
            F.Points C J →
              SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))) f),
          F.IsComm ∧
          (∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C) [IsAdicComplete J C], IsNilpotent J →

            Function.Injective (θ C J) ∧

            (∀ x : F.Points C J,
              (∀ j, x.val j ∈ J) ↔
                Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ (θ C J x).1 =
                  (L.one (Spec.map (CommRingCat.ofHom
                    ((Ideal.Quotient.mk J).comp ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))))).1) ∧

            (∀ P : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))) f,
              Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ P.1 =
                  (L.one (Spec.map (CommRingCat.ofHom
                    ((Ideal.Quotient.mk J).comp ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ)))))).1 →
                P ∈ Set.range (θ C J)) ∧

            (∀ x y : F.Points C J,
              θ C J (x + y) =
                L.mul (Spec.map (CommRingCat.ofHom ((algebraMap Rᵢ C).comp (algebraMap R Rᵢ))))
                  (θ C J x) (θ C J y)) ∧

            (∀ (C' : Type u) [CommRing C'] [Algebra Rᵢ C'] (J' : Ideal C') [IsAdicComplete J' C'],
              IsNilpotent J' →
                ∀ (φ : C →ₐ[Rᵢ] C') (x : F.Points C J) (x' : F.Points C' J'),
                  (∀ j, x'.val j = φ (x.val j)) →
                    (θ C' J' x').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (θ C J x).1)) ∧

          (∀ (u : A ⟶ A) (hu : u ≫ f = f),
            (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
              pushPt u hu (L.mul t P Q) = L.mul t (pushPt u hu P) (pushPt u hu Q)) →
            ∃ ρ : MvFormalGroup.End F,
              ∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C) [IsAdicComplete J C], IsNilpotent J →
                ∀ x : F.Points C J,
                  θ C J (MvFormalGroup.Hom.evalPoints ρ x) = pushPt u hu (θ C J x)) ∧

          (∀ ρ ρ' : MvFormalGroup.End F,
            (∀ (C : Type u) [CommRing C] [Algebra Rᵢ C] (J : Ideal C) [IsAdicComplete J C], IsNilpotent J →
              ∀ x : F.Points C J,
                MvFormalGroup.Hom.evalPoints ρ x = MvFormalGroup.Hom.evalPoints ρ' x) → ρ = ρ') := by
  obtain ⟨n, a, hspan, H⟩ :=
    AlgebraicGeometry.Smooth.exists_formallySmooth_chart_of_section hf (oneMor L) (oneMor_over L)
  refine ⟨n, a, hspan, fun i Rᵢ _ _ _ => ?_⟩
  obtain ⟨g, B, _, _, _, ε, x, ι, hx, hgen, hind, hnat, hinj, hε, hinv⟩ := H i Rᵢ
  let K : Chart L Rᵢ :=
    { g := g, B := B, ε := ε, x := x, ι := ι, hx := hx, hgen := hgen, hind := hind, hnat := hnat,
      hinj := hinj, hε := hε, hinv := hinv }
  refine ⟨K.g, K.F hL, K.θ hL, K.F_isComm hL, fun C _ _ J _ hJ => ⟨K.θ_injective hL hJ, K.θ_mem_iff hL hJ,
    K.mem_range_θ hL hJ, K.θ_add hL hJ, fun C' _ _ J' _ _ φ p p' h => K.θ_comp_coe hL hJ φ p p' h⟩,
    fun u hu hadd => K.clause_d hL u hu hadd, K.clause_e hL⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_mvFormalGroup_kernelOfReduction_of_smooth
end FermatProofs
end
