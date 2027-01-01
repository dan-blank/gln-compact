import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Modules.DualBasisBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
namespace FermatProofs.S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective


universe u v

open scoped BigOperators

namespace TraceDual

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

theorem sum_dual_apply_eq
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    {n' : ℕ} (y : Fin n' → M) (ψ : Fin n' → (M →ₗ[A] A)) (hyψ : ∀ m : M, ∑ j, ψ j m • y j = m)
    (f : M →ₗ[A] M) :
    ∑ j, ψ j (f (y j)) = ∑ i, φ i (f (x i)) := by
  calc ∑ j, ψ j (f (y j)) = ∑ j, ψ j (∑ i, φ i (f (y j)) • x i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hxφ]
    _ = ∑ j, ∑ i, φ i (f (y j)) * ψ j (x i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, ∑ j, ψ j (x i) * φ i (f (y j)) := by
        rw [Finset.sum_comm]
        simp only [mul_comm]
    _ = ∑ i, φ i (f (∑ j, ψ j (x i) • y j)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, φ i (f (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hyψ]

variable [Module.Finite A M] [Module.Projective A M]

theorem exists_dual_family :
    ∃ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)), ∀ m : M, ∑ i, φ i m • x i = m := by
  obtain ⟨n, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  refine ⟨n, fun i => π (Pi.single i 1), fun i => (LinearMap.proj i).comp s, fun m => ?_⟩
  have hsum : ∑ i, (s m i) • (Pi.single i (1 : A) : Fin n → A) = s m := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ∑ i, ((LinearMap.proj i).comp s) m • π (Pi.single i 1)
        = π (∑ i, (s m i) • (Pi.single i (1 : A) : Fin n → A)) := by
          simp only [map_sum, map_smul, LinearMap.coe_comp, Function.comp_apply,
            LinearMap.coe_proj, Function.eval]
    _ = m := by rw [hsum, ← LinearMap.comp_apply, hπs, LinearMap.id_apply]

end TraceDual

theorem solution
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ τ : (M →ₗ[A] M) →ₗ[A] A,
      ∀ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)),
        (∀ m : M, ∑ i, φ i m • x i = m) →
          ∀ f : M →ₗ[A] M, τ f = ∑ i, φ i (f (x i)) := by
  obtain ⟨n₀, y, ψ, hyψ⟩ := TraceDual.exists_dual_family (A := A) (M := M)
  refine ⟨{ toFun := fun f => ∑ j, ψ j (f (y j))
            map_add' := fun f g => by simp [Finset.sum_add_distrib]
            map_smul' := fun a f => by simp [Finset.mul_sum] }, ?_⟩
  intro n x φ hxφ f
  exact TraceDual.sum_dual_apply_eq x φ hxφ y ψ hyψ f
end S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective
end FermatProofs
section


universe u v

open scoped BigOperators

theorem Module.Finite.exists_trace_end_eq_sum_dual_apply_of_projective
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ τ : (M →ₗ[A] M) →ₗ[A] A,
      ∀ (n : ℕ) (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)),
        (∀ m : M, ∑ i, φ i m • x i = m) →
          ∀ f : M →ₗ[A] M, τ f = ∑ i, φ i (f (x i)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Finite_exists_trace_end_eq_sum_dual_apply_of_projective.solution
end
namespace FermatProofs.S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq


universe u v

open scoped BigOperators

namespace DualFamilyTraceRank

section DualFamily

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
  {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A))

def combo : (Fin n → A) →ₗ[A] M := ∑ i, (LinearMap.proj i).smulRight (x i)

theorem combo_apply (c : Fin n → A) : combo x c = ∑ i, c i • x i := by
  simp [combo, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem combo_pi (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) (m : M) : combo x (LinearMap.pi φ m) = m := by
  rw [combo_apply]
  simpa only [LinearMap.pi_apply] using hxφ m

theorem finite_of_dualFamily (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) : Module.Finite A M :=
  Module.Finite.of_surjective (combo x) fun m => ⟨LinearMap.pi φ m, combo_pi x φ hxφ m⟩

theorem projective_of_dualFamily (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) : Module.Projective A M :=
  Module.Projective.of_split (LinearMap.pi φ) (combo x) (LinearMap.ext fun m => combo_pi x φ hxφ m)

theorem sum_dual_apply_eq_finrank [Module.Free A M] [Module.Finite A M]
    (hxφ : ∀ m : M, ∑ i, φ i m • x i = m) :
    ∑ i, φ i (x i) = (Module.finrank A M : A) := by
  have hid : (LinearMap.id : M →ₗ[A] M) = ∑ i, (φ i).smulRight (x i) := by
    ext m
    simp only [LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply]
    exact (hxφ m).symm
  have h := LinearMap.trace_id A M
  rw [hid, map_sum] at h
  simpa only [LinearMap.trace_smulRight] using h

end DualFamily

end DualFamilyTraceRank

theorem solution
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    (d : ℕ) (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = d) :
    ∑ i, φ i (x i) = (d : A) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_localization
  intro J hJ
  rw [map_sub, map_natCast, sub_eq_zero, map_sum]
  have hbc : IsBaseChange (Localization.AtPrime J) (LocalizedModule.mkLinearMap J.primeCompl M) :=
    IsLocalizedModule.isBaseChange J.primeCompl (Localization.AtPrime J) (LocalizedModule.mkLinearMap J.primeCompl M)
  obtain ⟨φ', h1, h2⟩ :=
    IsBaseChange.exists_dual_comp_eq_algebraMap_and_sum_smul_eq
      (LocalizedModule.mkLinearMap J.primeCompl M) hbc x φ hxφ
  have : Module.Finite (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    DualFamilyTraceRank.finite_of_dualFamily _ φ' h2
  have : Module.Projective (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    DualFamilyTraceRank.projective_of_dualFamily _ φ' h2
  have : Module.Free (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank (Localization.AtPrime J) (LocalizedModule J.primeCompl M) = d := by
    have := hd ⟨J, hJ.isPrime⟩
    rwa [Module.rankAtStalk] at this
  calc ∑ i, algebraMap A (Localization.AtPrime J) (φ i (x i))
      = ∑ i, φ' i (LocalizedModule.mkLinearMap J.primeCompl M (x i)) := by simp_rw [h1]
    _ = (Module.finrank (Localization.AtPrime J) (LocalizedModule J.primeCompl M) : Localization.AtPrime J) :=
        DualFamilyTraceRank.sum_dual_apply_eq_finrank _ φ' h2
    _ = (d : Localization.AtPrime J) := by rw [hrank]
end S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq
end FermatProofs
section


universe u v

open scoped BigOperators

theorem Module.sum_dual_apply_eq_natCast_of_rankAtStalk_eq
    {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (φ : Fin n → (M →ₗ[A] A)) (hxφ : ∀ m : M, ∑ i, φ i m • x i = m)
    (d : ℕ) (hd : ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = d) :
    ∑ i, φ i (x i) = (d : A) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_sum_dual_apply_eq_natCast_of_rankAtStalk_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_IsAffineHom_isPushout_map_appLE_appLE_map_of_isAffineOpen


universe u

open CategoryTheory AlgebraicGeometry

namespace AffineHomSectionsPushout

theorem main
    {V W : Scheme.{u}} (γ : W ⟶ V) [IsAffineHom γ] {U U' : V.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    IsPushout (V.presheaf.map (homOfLE h).op) (γ.appLE U' (γ ⁻¹ᵁ U') le_rfl)
      (γ.appLE U (γ ⁻¹ᵁ U) le_rfl) (W.presheaf.map (homOfLE (γ.preimage_mono h)).op) := by
  have H : IsPullback γ (𝟙 W) (𝟙 V) γ := IsPullback.of_vert_isIso ⟨by simp⟩
  have hUST : γ ⁻¹ᵁ U' ≤ γ ⁻¹ᵁ U' := le_rfl
  have hUSX : U ≤ (𝟙 V) ⁻¹ᵁ U' := h
  have hUY : γ ⁻¹ᵁ U = γ ⁻¹ᵁ U ⊓ (𝟙 W) ⁻¹ᵁ (γ ⁻¹ᵁ U') :=
    (inf_eq_left.mpr (γ.preimage_mono h)).symm
  have key := (isIso_pushoutSection_iff H hUST hUSX hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY hU' (hU'.preimage γ) hU)
  have e1 : (𝟙 V : V ⟶ V).appLE U' U hUSX = V.presheaf.map (homOfLE h).op := by
    dsimp only [Scheme.Hom.appLE]
    rw [Scheme.Hom.id_app]
    erw [Category.id_comp]
    try rfl
  have e2 : (𝟙 W : W ⟶ W).appLE (γ ⁻¹ᵁ U') (γ ⁻¹ᵁ U) (by rw [hUY]; exact inf_le_right) =
      W.presheaf.map (homOfLE (γ.preimage_mono h)).op := by
    dsimp only [Scheme.Hom.appLE]
    rw [Scheme.Hom.id_app]
    erw [Category.id_comp]
    try rfl
  rw [e1, e2] at key
  exact key

end AffineHomSectionsPushout

theorem solution
    {V W : Scheme.{u}} (γ : W ⟶ V) [IsAffineHom γ] {U U' : V.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    IsPushout (V.presheaf.map (homOfLE h).op) (γ.appLE U' (γ ⁻¹ᵁ U') le_rfl)
      (γ.appLE U (γ ⁻¹ᵁ U) le_rfl) (W.presheaf.map (homOfLE (γ.preimage_mono h)).op) := by
  exact AffineHomSectionsPushout.main γ hU hU' h
end S_AlgebraicGeometry_IsAffineHom_isPushout_map_appLE_appLE_map_of_isAffineOpen
end FermatProofs
section


universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.IsAffineHom.isPushout_map_appLE_appLE_map_of_isAffineOpen
    {V W : Scheme.{u}} (γ : W ⟶ V) [IsAffineHom γ] {U U' : V.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    IsPushout (V.presheaf.map (homOfLE h).op) (γ.appLE U' (γ ⁻¹ᵁ U') le_rfl)
      (γ.appLE U (γ ⁻¹ᵁ U) le_rfl) (W.presheaf.map (homOfLE (γ.preimage_mono h)).op) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IsAffineHom_isPushout_map_appLE_appLE_map_of_isAffineOpen.solution
end
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit


noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped BigOperators

namespace PushforwardUnitRetraction

variable {R : Type u} [CommRing R] {V W : Scheme.{u}}

abbrev secHom (γ : W ⟶ V) (U : V.Opens) : Γ(V, U) →+* Γ(W, γ ⁻¹ᵁ U) :=
  (γ.appLE U (γ ⁻¹ᵁ U) le_rfl).hom

@[reducible] def secAlg (γ : W ⟶ V) (U : V.Opens) : Algebra Γ(V, U) Γ(W, γ ⁻¹ᵁ U) :=
  (secHom γ U).toAlgebra

section PerOpen

variable (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]

theorem finite_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Module.Finite Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) := by
  have h := IsFinite.finite_app γ U.1 U.2
  rw [Scheme.Hom.app_eq_appLE] at h
  exact h

theorem flat_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Module.Flat Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) :=
  HasRingHomProperty.appLE @Flat γ inferInstance U ⟨γ ⁻¹ᵁ U.1, U.2.preimage γ⟩ le_rfl

theorem finitePresentation_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Algebra.FinitePresentation Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) :=
  HasRingHomProperty.appLE @LocallyOfFinitePresentation γ inferInstance U ⟨γ ⁻¹ᵁ U.1, U.2.preimage γ⟩ le_rfl

theorem projective_sec (U : V.affineOpens) :
    letI := secAlg γ U.1
    Module.Projective Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) := by
  let := secAlg γ U.1
  have := finite_sec γ U
  have := flat_sec γ U
  have := finitePresentation_sec γ U
  have := Module.FinitePresentation.of_finite_of_finitePresentation Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1)
  exact Module.freeLocus_eq_univ_iff.mp Module.freeLocus_eq_univ

theorem finrank_secHom (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) :
    ∀ q, (secHom γ U.1).finrank q = d := by
  have : IsAffine U.1 := U.2
  have : IsAffine (γ ⁻¹ᵁ U.1 : W.Opens) := U.2.preimage γ
  have h1 : ∀ y, (γ ∣_ U.1).finrank y = d := fun y => by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_morphismRestrict γ U.1).flip]
    exact hd _
  have hfin : (γ ∣_ U.1).appTop.hom.Finite := (γ ∣_ U.1).finite_appTop
  have hflat : (γ ∣_ U.1).appTop.hom.Flat := (γ ∣_ U.1).flat_appTop
  have : IsFinite (Spec.map (γ ∣_ U.1).appTop) := (IsFinite.SpecMap_iff _).mpr hfin
  have : Flat (Spec.map (γ ∣_ U.1).appTop) := Flat.SpecMap_iff.mpr hflat
  have sq : IsPullback (γ ⁻¹ᵁ U.1).toScheme.isoSpec.hom (γ ∣_ U.1) (Spec.map (γ ∣_ U.1).appTop)
      (U.1 : V.Opens).toScheme.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality (γ ∣_ U.1)⟩
  have h2 : ∀ p, (γ ∣_ U.1).appTop.hom.finrank p = d := fun p => by
    obtain ⟨y, rfl⟩ := (U.1 : V.Opens).toScheme.isoSpec.hom.surjective p
    rw [← Scheme.Hom.finrank_SpecMap_eq_finrank hfin hflat, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ sq]
    exact h1 y

  have happ : (γ ∣_ U.1).appTop = (U.1 : V.Opens).topIso.hom ≫ γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl ≫ (γ ⁻¹ᵁ U.1).topIso.inv := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict]; exact Scheme.Hom.resLE_app_top γ le_rfl
  intro q
  have hfinLE : (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.Finite := by
    have h := IsFinite.finite_app γ U.1 U.2
    rwa [Scheme.Hom.app_eq_appLE] at h
  have hflatLE : (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.Flat :=
    HasRingHomProperty.appLE @Flat γ inferInstance U ⟨γ ⁻¹ᵁ U.1, U.2.preimage γ⟩ le_rfl
  have he₁ : Function.Bijective (U.1 : V.Opens).topIso.hom.hom :=
    ConcreteCategory.bijective_of_isIso (U.1 : V.Opens).topIso.hom
  have he₂ : Function.Bijective (γ ⁻¹ᵁ U.1).topIso.inv.hom :=
    ConcreteCategory.bijective_of_isIso (γ ⁻¹ᵁ U.1).topIso.inv
  have h1' : ((γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.comp (U.1 : V.Opens).topIso.hom.hom).Finite :=
    hfinLE.comp (RingHom.Finite.of_surjective _ he₁.2)
  have h2' : ((γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.comp (U.1 : V.Opens).topIso.hom.hom).Flat :=
    (RingHom.Flat.of_bijective he₁).comp hflatLE
  have heq : (γ ∣_ U.1).appTop.hom =
      (γ ⁻¹ᵁ U.1).topIso.inv.hom.comp ((γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom.comp (U.1 : V.Opens).topIso.hom.hom) := by
    rw [happ]; rfl
  rw [← RingHom.finrank_comp_right_of_bijective (U.1 : V.Opens).topIso.hom.hom _ he₁ hfinLE hflatLE
      (PrimeSpectrum.comap (U.1 : V.Opens).topIso.hom.hom q) q rfl,
    ← RingHom.finrank_comp_left_of_bijective _ (γ ⁻¹ᵁ U.1).topIso.inv.hom he₂ h1' h2', ← heq]
  exact h2 _

theorem rankAtStalk_sec (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) :
    letI := secAlg γ U.1
    ∀ q : PrimeSpectrum Γ(V, U.1), Module.rankAtStalk (R := Γ(V, U.1)) Γ(W, γ ⁻¹ᵁ U.1) q = d := by
  intro q
  have := finrank_secHom γ d hd U q
  rwa [RingHom.finrank] at this

theorem exists_dualFamily (U : V.affineOpens) :
    letI := secAlg γ U.1
    ∃ (n : ℕ) (x : Fin n → Γ(W, γ ⁻¹ᵁ U.1))
      (φ : Fin n → (Γ(W, γ ⁻¹ᵁ U.1) →ₗ[Γ(V, U.1)] Γ(V, U.1))),
      ∀ m : Γ(W, γ ⁻¹ᵁ U.1), ∑ i, φ i m • x i = m := by
  let := secAlg γ U.1
  have := finite_sec γ U
  have := projective_sec γ U
  obtain ⟨n, f, g, -, -, hfg⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1)
  refine ⟨n, fun i => f (Pi.basisFun Γ(V, U.1) (Fin n) i), fun i => (LinearMap.proj i).comp g,
    fun m => ?_⟩
  have hm : f (g m) = m := by simpa using LinearMap.congr_fun hfg m
  have hsum := (Pi.basisFun Γ(V, U.1) (Fin n)).sum_repr (g m)
  simp only [Pi.basisFun_repr] at hsum
  conv_rhs => rw [← hm, ← hsum]
  simp only [map_sum, map_smul, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]

def tr (U : V.affineOpens) :
    letI := secAlg γ U.1
    Γ(W, γ ⁻¹ᵁ U.1) →ₗ[Γ(V, U.1)] Γ(V, U.1) :=
  letI := secAlg γ U.1
  haveI := finite_sec γ U
  haveI := projective_sec γ U
  (Module.Finite.exists_trace_end_eq_sum_dual_apply_of_projective
      (A := Γ(V, U.1)) (M := Γ(W, γ ⁻¹ᵁ U.1))).choose ∘ₗ
    LinearMap.mul Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1)

theorem tr_eq_sum (U : V.affineOpens) :
    letI := secAlg γ U.1
    ∀ (n : ℕ) (x : Fin n → Γ(W, γ ⁻¹ᵁ U.1))
      (φ : Fin n → (Γ(W, γ ⁻¹ᵁ U.1) →ₗ[Γ(V, U.1)] Γ(V, U.1))),
      (∀ m : Γ(W, γ ⁻¹ᵁ U.1), ∑ i, φ i m • x i = m) →
        ∀ b : Γ(W, γ ⁻¹ᵁ U.1), tr γ U b = ∑ i, φ i (b * x i) := by
  let := secAlg γ U.1
  have := finite_sec γ U
  have := projective_sec γ U
  intro n x φ hxφ b
  have := (Module.Finite.exists_trace_end_eq_sum_dual_apply_of_projective
      (A := Γ(V, U.1)) (M := Γ(W, γ ⁻¹ᵁ U.1))).choose_spec n x φ hxφ (LinearMap.mul Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) b)
  exact this

theorem tr_secHom_mul (U : V.affineOpens) (a : Γ(V, U.1)) (b : Γ(W, γ ⁻¹ᵁ U.1)) :
    tr γ U (secHom γ U.1 a * b) = a * tr γ U b := by
  let := secAlg γ U.1
  have : secHom γ U.1 a * b = a • b := rfl
  rw [this, map_smul, smul_eq_mul]

theorem tr_one (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) :
    tr γ U 1 = (d : Γ(V, U.1)) := by
  let := secAlg γ U.1
  obtain ⟨n, x, φ, hxφ⟩ := exists_dualFamily γ U
  rw [tr_eq_sum γ U n x φ hxφ 1]
  simp only [one_mul]
  exact Module.sum_dual_apply_eq_natCast_of_rankAtStalk_eq x φ hxφ d (rankAtStalk_sec γ d hd U)

theorem tr_res {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (b : Γ(W, γ ⁻¹ᵁ U'.1)) :
    tr γ U ((W.presheaf.map (homOfLE (γ.preimage_mono h)).op).hom b) =
      (V.presheaf.map (homOfLE h).op).hom (tr γ U' b) := by
  classical

  let ρ : Γ(V, U'.1) →+* Γ(V, U.1) := (V.presheaf.map (homOfLE h).op).hom
  let σ : Γ(W, γ ⁻¹ᵁ U'.1) →+* Γ(W, γ ⁻¹ᵁ U.1) := (W.presheaf.map (homOfLE (γ.preimage_mono h)).op).hom
  have hcomm : (secHom γ U.1).comp ρ = σ.comp (secHom γ U'.1) := by
    have := (AlgebraicGeometry.IsAffineHom.isPushout_map_appLE_appLE_map_of_isAffineOpen γ U.2 U'.2 h).w

    have := congrArg CommRingCat.Hom.hom this
    simpa only [CommRingCat.hom_comp] using this
  let algA'A : Algebra Γ(V, U'.1) Γ(V, U.1) := ρ.toAlgebra
  let algA'B' : Algebra Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U'.1) := secAlg γ U'.1
  let algAB : Algebra Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) := secAlg γ U.1
  let algB'B : Algebra Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1) := σ.toAlgebra
  let algA'B : Algebra Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U.1) := ((secHom γ U.1).comp ρ).toAlgebra
  have st1 : IsScalarTower Γ(V, U'.1) Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U.1) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have st2 : IsScalarTower Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1) :=
    IsScalarTower.of_algebraMap_eq' hcomm
  have hpo : Algebra.IsPushout Γ(V, U'.1) Γ(V, U.1) Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (AlgebraicGeometry.IsAffineHom.isPushout_map_appLE_appLE_map_of_isAffineOpen γ U.2 U'.2 h)
  have hbc := hpo.out
  set f₀ := (IsScalarTower.toAlgHom Γ(V, U'.1) Γ(W, γ ⁻¹ᵁ U'.1) Γ(W, γ ⁻¹ᵁ U.1)).toLinearMap with hf₀
  have hf₀σ : ∀ m, f₀ m = σ m := fun m => rfl
  obtain ⟨n, x, φ, hxφ⟩ := exists_dualFamily γ U'
  obtain ⟨φ', hφ'1, hφ'2⟩ :=
    IsBaseChange.exists_dual_comp_eq_algebraMap_and_sum_smul_eq f₀ hbc x φ hxφ
  rw [tr_eq_sum γ U' n x φ hxφ b, tr_eq_sum γ U n (fun i => f₀ (x i)) φ' hφ'2 (σ b), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf₀σ, ← map_mul, ← hf₀σ, hφ'1]
  rfl

end PerOpen

section Retraction

p2m_open "AlgebraicGeometry.OModulePresheaf"

variable (π : V ⟶ Spec (.of R))

include π

theorem isUnit_natCast {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) : IsUnit ((d : ℕ) : Γ(V, U)) := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom π U
  simpa only [map_natCast] using hdu.map (algebraMap R Γ(V, U))

def dinv {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) : Γ(V, U) :=
  ((isUnit_natCast π hdu U).unit⁻¹ : Γ(V, U)ˣ)

theorem natCast_mul_natInverseSection {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) :
    (d : Γ(V, U)) * dinv π hdu U = 1 := by
  show ((isUnit_natCast π hdu U).unit : Γ(V, U)) * _ = 1
  rw [dinv, Units.mul_inv]

theorem natInverseSection_mul_natCast {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.Opens) :
    dinv π hdu U * (d : Γ(V, U)) = 1 := by
  rw [mul_comm, natCast_mul_natInverseSection]

theorem map_natInverseSection {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) {U U' : V.Opens} (h : U ≤ U') :
    (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U') = dinv π hdu U := by
  have h1 : (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U') * (d : Γ(V, U)) = 1 := by
    rw [← map_natCast (V.presheaf.map (homOfLE h).op).hom d, ← map_mul, natInverseSection_mul_natCast, map_one]
  calc (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U')
      = (V.presheaf.map (homOfLE h).op).hom (dinv π hdu U') * ((d : Γ(V, U)) * dinv π hdu U) := by
        rw [natCast_mul_natInverseSection, mul_one]
    _ = dinv π hdu U := by rw [← mul_assoc, h1, one_mul]

def rfun (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) (U : V.affineOpens) (b : Γ(W, γ ⁻¹ᵁ U.1)) : Γ(V, U.1) :=
  dinv π hdu U.1 * tr γ U b

section RFun

variable (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
  {d : ℕ} (hdu : IsUnit ((d : ℕ) : R))

include hdu

theorem sectionRetraction_add (U : V.affineOpens) (b b' : Γ(W, γ ⁻¹ᵁ U.1)) :
    rfun π γ hdu U (b + b') = rfun π γ hdu U b + rfun π γ hdu U b' := by
  simp only [rfun, map_add, mul_add]

theorem sectionRetraction_secHom_mul (U : V.affineOpens) (a : Γ(V, U.1)) (b : Γ(W, γ ⁻¹ᵁ U.1)) :
    rfun π γ hdu U (secHom γ U.1 a * b) = a * rfun π γ hdu U b := by
  simp only [rfun, tr_secHom_mul, mul_left_comm]

theorem sectionRetraction_algebraMap_mul (U : V.affineOpens) (r : R) (b : Γ(W, γ ⁻¹ᵁ U.1)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U.1
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (γ ≫ π) (γ ⁻¹ᵁ U.1)
    rfun π γ hdu U (algebraMap R Γ(W, γ ⁻¹ᵁ U.1) r * b) = algebraMap R Γ(V, U.1) r * rfun π γ hdu U b := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom π U.1
  let := Scheme.TwoAffineOpenCover.algebraOfHom (γ ≫ π) (γ ⁻¹ᵁ U.1)
  rw [← OModulePresheaf.appLE_algebraMap (π := π) γ U.1 r]
  exact sectionRetraction_secHom_mul π γ hdu U _ b

theorem sectionRetraction_restrict {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (b : Γ(W, γ ⁻¹ᵁ U'.1)) :
    rfun π γ hdu U ((W.presheaf.map (homOfLE (γ.preimage_mono h)).op).hom b)
      = (V.presheaf.map (homOfLE h).op).hom (rfun π γ hdu U' b) := by
  simp only [rfun, map_mul, map_natInverseSection, tr_res γ h]

theorem sectionRetraction_secHom (hd : ∀ x : V, γ.finrank x = d) (U : V.affineOpens) (a : Γ(V, U.1)) :
    rfun π γ hdu U (secHom γ U.1 a) = a := by
  rw [← mul_one (secHom γ U.1 a), sectionRetraction_secHom_mul, rfun, tr_one γ d hd U, natInverseSection_mul_natCast, mul_one]

end RFun

def retraction (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    {d : ℕ} (hdu : IsUnit ((d : ℕ) : R)) : AffHom (pushforwardUnit π γ) (unit π) where
  app U :=
    { toFun := fun b => (show (unit π).obj U.1 from rfun π γ hdu U (show Γ(W, γ ⁻¹ᵁ U.1) from b))
      map_add' := fun b b' => sectionRetraction_add π γ hdu U b b'
      map_smul' := fun r b => sectionRetraction_algebraMap_mul π γ hdu U r b }
  app_smul U a b := sectionRetraction_secHom_mul π γ hdu U a b
  naturality {U U'} h := LinearMap.ext fun b => sectionRetraction_restrict π γ hdu h b

theorem retraction_secHom (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    {d : ℕ} (hd : ∀ x : V, γ.finrank x = d) (hdu : IsUnit ((d : ℕ) : R)) (U : V.affineOpens) (a : Γ(V, U.1)) :
    (retraction π γ hdu).app U (show (pushforwardUnit π γ).obj U.1 from secHom γ U.1 a)
      = (show (unit π).obj U.1 from a) :=
  sectionRetraction_secHom π γ hdu hd U a

end Retraction

end PushforwardUnitRetraction

open AlgebraicGeometry.OModulePresheaf in
theorem solution
    {R : Type u} [CommRing R] {V W : Scheme.{u}} (π : V ⟶ Spec (.of R))
    (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (hdu : IsUnit ((d : ℕ) : R)) :
    ∃ r : OModulePresheaf.AffHom (OModulePresheaf.pushforwardUnit π γ) (OModulePresheaf.unit π),
      ∀ (U : V.affineOpens) (a : Γ(V, U.1)),
        r.app U (show (OModulePresheaf.pushforwardUnit π γ).obj U.1 from
            (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom a) =
          (show (OModulePresheaf.unit π).obj U.1 from a) :=
  ⟨PushforwardUnitRetraction.retraction π γ hdu, fun U a => PushforwardUnitRetraction.retraction_secHom π γ hd hdu U a⟩
end
end S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit
end FermatProofs
section


universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit
    {R : Type u} [CommRing R] {V W : Scheme.{u}} (π : V ⟶ Spec (.of R))
    (γ : W ⟶ V) [IsFinite γ] [Flat γ] [LocallyOfFinitePresentation γ]
    (d : ℕ) (hd : ∀ x : V, γ.finrank x = d) (hdu : IsUnit ((d : ℕ) : R)) :
    ∃ r : OModulePresheaf.AffHom (OModulePresheaf.pushforwardUnit π γ) (OModulePresheaf.unit π),
      ∀ (U : V.affineOpens) (a : Γ(V, U.1)),
        r.app U (show (OModulePresheaf.pushforwardUnit π γ).obj U.1 from
            (γ.appLE U.1 (γ ⁻¹ᵁ U.1) le_rfl).hom a) =
          (show (OModulePresheaf.unit π).obj U.1 from a) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul


noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian TensorProduct

namespace CohomologyVanishingNsmulDescent

p2m_open "AlgebraicGeometry.OModulePresheaf"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

section Functoriality

variable [IsSeparated π] (K : V.OrderedAffineCover) {F G H : OModulePresheaf π}

theorem HSuccMap_comp_apply (ψ : AffHom G H) (φ : AffHom F G) (i : ℕ) (x : F.HSucc K i) :
    (ψ.comp φ).HSuccMap K i x = ψ.HSuccMap K i (φ.HSuccMap K i x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [AffHom.HSuccMap_mk, AffHom.HSuccMap_mk, AffHom.HSuccMap_mk]
    rfl

theorem HSuccMap_eq_self_of_forall_app (φ : AffHom F F) (hφ : ∀ (U : V.affineOpens) (x : F.obj U.1), φ.app U x = x)
    (i : ℕ) (x : F.HSucc K i) : φ.HSuccMap K i x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [AffHom.HSuccMap_mk]
    congr 1
    apply Subtype.ext
    funext s
    exact hφ _ _

theorem HSuccMap_injective_of_leftInverse (φ : AffHom F G) (ψ : AffHom G F)
    (h : ∀ (U : V.affineOpens) (x : F.obj U.1), ψ.app U (φ.app U x) = x) (i : ℕ) :
    Function.Injective (φ.HSuccMap K i) := by
  intro x y hxy
  have hx := HSuccMap_eq_self_of_forall_app K (ψ.comp φ) (fun U z => h U z) i x
  have hy := HSuccMap_eq_self_of_forall_app K (ψ.comp φ) (fun U z => h U z) i y
  rw [HSuccMap_comp_apply] at hx hy
  rw [← hx, ← hy, hxy]

end Functoriality

section Twist

variable {F G : OModulePresheaf π} (L : V.Modules)

def twistMap (φ : AffHom F G) : AffHom (F.twist L) (G.twist L) where
  app U :=
    { toFun := fun t => TensorProduct.map (φ.appSections U) LinearMap.id t
      map_add' := fun s t => map_add _ s t
      map_smul' := fun r t =>
        (TensorProduct.map (φ.appSections U) LinearMap.id).map_smul
          ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := LinearMap.map_smul (TensorProduct.map (φ.appSections U) LinearMap.id) a t
  naturality {U U'} h := by
    refine LinearMap.ext fun t => ?_
    show TensorProduct.map (φ.appSections U) LinearMap.id (F.tensorResₛₗ (ofModules π L) h t) =
      G.tensorResₛₗ (ofModules π L) h (TensorProduct.map (φ.appSections U') LinearMap.id t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      rw [tensorResₛₗ_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, tensorResₛₗ_tmul]
      simp only [AffHom.appSections_apply, LinearMap.id_apply]
      rw [φ.naturality_apply h x]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

theorem twistMap_tmul (φ : AffHom F G) (U : V.affineOpens) (x : F.obj U.1) (y : Γ(L, U.1)) :
    (twistMap L φ).app U (show (F.twist L).obj U.1 from x ⊗ₜ[Γ(V, U.1)] (show (ofModules π L).obj U.1 from y)) =
      (show (G.twist L).obj U.1 from φ.app U x ⊗ₜ[Γ(V, U.1)] (show (ofModules π L).obj U.1 from y)) := rfl

end Twist

section UnitCounit

variable (π) {W : Scheme.{u}} (γ : W ⟶ V) (M : V.Modules)

def pushforwardUnitOneSection (U : V.Opens) : (pushforwardUnit π γ).obj U :=
  show Γ(W, γ ⁻¹ᵁ U) from 1

theorem pushforwardUnitOneSection_res {U U' : V.Opens} (h : U ≤ U') : (pushforwardUnit π γ).res h (pushforwardUnitOneSection π γ U') = pushforwardUnitOneSection π γ U :=
  map_one (W.presheaf.map (homOfLE ((TopologicalSpace.Opens.map γ.base).monotone h)).op).hom

def unitTwist : AffHom (ofModules π M) ((pushforwardUnit π γ).twist M) where
  app U :=
    { toFun := fun x => (show ((pushforwardUnit π γ).twist M).obj U.1 from pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x)
      map_add' := fun x y => TensorProduct.tmul_add _ x y
      map_smul' := fun r x => by
        show pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r • x) =
          (Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r • (pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x)
        rw [TensorProduct.tmul_smul] }
  app_smul U a x := by
    show pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] (a • x) = a • (pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x)
    rw [TensorProduct.tmul_smul]
  naturality {U U'} h := by
    refine LinearMap.ext fun x => ?_
    show pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] ((ofModules π M).res h x) =
      (pushforwardUnit π γ).tensorResₛₗ (ofModules π M) h (pushforwardUnitOneSection π γ U'.1 ⊗ₜ[Γ(V, U'.1)] x)
    rw [tensorResₛₗ_tmul, pushforwardUnitOneSection_res]

theorem unitTwist_app (U : V.affineOpens) (x : (ofModules π M).obj U.1) :
    (unitTwist π γ M).app U x =
      (show ((pushforwardUnit π γ).twist M).obj U.1 from pushforwardUnitOneSection π γ U.1 ⊗ₜ[Γ(V, U.1)] x) := rfl

def counitLin (U : V.Opens) :
    (OModulePresheaf.unit π).obj U ⊗[Γ(V, U)] (ofModules π M).obj U →ₗ[Γ(V, U)] (ofModules π M).obj U :=
  TensorProduct.lift (LinearMap.lsmul Γ(V, U) ((ofModules π M).obj U))

theorem counitLin_tmul (U : V.Opens) (a : (OModulePresheaf.unit π).obj U) (x : (ofModules π M).obj U) :
    counitLin π M U (a ⊗ₜ[Γ(V, U)] x) = (show Γ(V, U) from a) • x :=
  TensorProduct.lift.tmul _ _

def counitTwist : AffHom ((OModulePresheaf.unit π).twist M) (ofModules π M) where
  app U :=
    { toFun := fun t => counitLin π M U.1 t
      map_add' := fun s t => map_add _ s t
      map_smul' := fun r t => (counitLin π M U.1).map_smul
          ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := (counitLin π M U.1).map_smul a t
  naturality {U U'} h := by
    refine LinearMap.ext fun t => ?_
    show counitLin π M U.1 ((OModulePresheaf.unit π).tensorResₛₗ (ofModules π M) h t) =
      (ofModules π M).res h (counitLin π M U'.1 t)
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
    | tmul a x =>
      rw [tensorResₛₗ_tmul, counitLin_tmul, counitLin_tmul]
      exact ((ofModules π M).res_smul h _ _).symm
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

theorem counitTwist_app_tmul (U : V.affineOpens) (a : (OModulePresheaf.unit π).obj U.1) (x : (ofModules π M).obj U.1) :
    (counitTwist π M).app U (show ((OModulePresheaf.unit π).twist M).obj U.1 from a ⊗ₜ[Γ(V, U.1)] x) =
      (show Γ(V, U.1) from a) • x :=
  counitLin_tmul π M U.1 a x

end UnitCounit

end CohomologyVanishingNsmulDescent

open _root_.AlgebraicGeometry.OModulePresheaf in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : (n : K) ≠ 0)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (𝓝 : A.Modules) (e : 𝓝 ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓜)
    (𝒦 𝒦' : A.OrderedAffineCover) (i : ℕ)
    (h : Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒦' i)) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓜).HSucc 𝒦 i) := by
  classical
  have := hA.proper
  have := hA.smooth
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  obtain ⟨-, -, hfinγ, hflatγ, -, hrank⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
      K f L hc hA g n hn0
  have := hfinγ
  have := hflatγ
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation (L.schemeNsmul n) := inferInstance

  have hdu : IsUnit (((n ^ (2 * g) : ℕ)) : K) := by
    rw [Nat.cast_pow]
    exact (isUnit_iff_ne_zero.mpr hn).pow _
  obtain ⟨r, hr⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_affHom_pushforwardUnit_unit_retraction_of_finrank_eq_of_isUnit
      f (L.schemeNsmul n) (n ^ (2 * g)) hrank hdu

  have h𝓜loc := h𝓜.1
  have hγ𝓜loc := (h𝓜.pullback (L.schemeNsmul n)).1
  have h𝓝loc : ∀ x : A, ∃ (U : A.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓝 ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := fun x => by
    obtain ⟨U, hx, ⟨eU⟩⟩ := hγ𝓜loc x
    exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ eU⟩⟩

  have hover : L.schemeNsmul n ≫ f = f := L.schemeNsmul_over n
  have : IsSeparated (L.schemeNsmul n ≫ f) := by rw [hover]; infer_instance
  have h1 : Subsingleton ((OModulePresheaf.ofModules (L.schemeNsmul n ≫ f) 𝓝).HSucc 𝒦' i) := by
    rw [hover]; exact h
  obtain ⟨-, hcov⟩ :=
    AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
      (L.schemeNsmul n ≫ f) 𝓝
      (AlgebraicGeometry.OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial _ 𝓝 h𝓝loc)
      (𝒦.comap (L.schemeNsmul n)) 𝒦'
  obtain ⟨ecov⟩ := hcov i
  have h2 : Subsingleton ((OModulePresheaf.ofModules (L.schemeNsmul n ≫ f) 𝓝).HSucc (𝒦.comap (L.schemeNsmul n)) i) :=
    ecov.injective.subsingleton
  obtain ⟨-, hiso, -⟩ :=
    AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso (L.schemeNsmul n ≫ f) e.symm
      (𝒦.comap (L.schemeNsmul n))
  obtain ⟨eiso⟩ := hiso i
  have h3 : Subsingleton ((OModulePresheaf.ofModules (L.schemeNsmul n ≫ f)
      ((Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓜)).HSucc (𝒦.comap (L.schemeNsmul n)) i) :=
    eiso.injective.subsingleton
  obtain ⟨-, h764⟩ :=
    AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_pullback_comap_twist_pushforwardUnit
      f (L.schemeNsmul n) 𝒦 𝓜 h𝓜loc
  obtain ⟨obj72⟩ := h764 i
  have h4 : Subsingleton (((OModulePresheaf.pushforwardUnit f (L.schemeNsmul n)).twist 𝓜).HSucc 𝒦 i) :=
    obj72.symm.injective.subsingleton

  let u := CohomologyVanishingNsmulDescent.unitTwist f (L.schemeNsmul n) 𝓜
  let ρ : AffHom ((OModulePresheaf.pushforwardUnit f (L.schemeNsmul n)).twist 𝓜) (OModulePresheaf.ofModules f 𝓜) :=
    (CohomologyVanishingNsmulDescent.counitTwist f 𝓜).comp (CohomologyVanishingNsmulDescent.twistMap 𝓜 r)
  have hρu : ∀ (U : A.affineOpens) (x : (OModulePresheaf.ofModules f 𝓜).obj U.1), ρ.app U (u.app U x) = x := by
    intro U x
    have h1r : r.app U (CohomologyVanishingNsmulDescent.pushforwardUnitOneSection f (L.schemeNsmul n) U.1) = (show (OModulePresheaf.unit f).obj U.1 from (1 : Γ(A, U.1))) := by
      have := hr U 1
      rw [map_one] at this
      exact this
    show (CohomologyVanishingNsmulDescent.counitTwist f 𝓜).app U ((CohomologyVanishingNsmulDescent.twistMap 𝓜 r).app U ((CohomologyVanishingNsmulDescent.unitTwist f (L.schemeNsmul n) 𝓜).app U x)) = x
    rw [CohomologyVanishingNsmulDescent.unitTwist_app, CohomologyVanishingNsmulDescent.twistMap_tmul, h1r, CohomologyVanishingNsmulDescent.counitTwist_app_tmul]
    exact one_smul _ x
  exact (CohomologyVanishingNsmulDescent.HSuccMap_injective_of_leftInverse 𝒦 u ρ hρu i).subsingleton
end
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : (n : K) ≠ 0)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (𝓝 : A.Modules) (e : 𝓝 ≅ (Scheme.Modules.pullback (L.schemeNsmul n)).obj 𝓜)
    (𝒦 𝒦' : A.OrderedAffineCover) (i : ℕ)
    (h : Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒦' i)) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓜).HSucc 𝒦 i) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_subsingleton_HSucc_of_subsingleton_HSucc_pullback_schemeNsmul.solution
end
