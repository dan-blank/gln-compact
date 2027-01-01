import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaLevel.IntertwinerExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.LevelRigidity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.LocalReframeThetaAdapted
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ThetaAdaptedClosedImmersion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.PolarisedAbelianSchemes.ThetaModuliOfFramedTheta
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter


noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace SchrodingerRepresentation
namespace ReframeThetaAdapted

section MulFam

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))

abbrev Sec : Type := Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)

theorem baseScalar_mul (r r' : R) : baseScalar f t (r * r') = baseScalar f t r * baseScalar f t r' :=
  map_mul (baseScalarHom f t) r r'
theorem baseScalar_zero : baseScalar f t 0 = 0 := map_zero (baseScalarHom f t)
theorem baseScalar_one : baseScalar f t 1 = 1 := map_one (baseScalarHom f t)
theorem baseScalar_sum {ι : Type} (s : Finset ι) (r : ι → R) :
    baseScalar f t (∑ i ∈ s, r i) = ∑ i ∈ s, baseScalar f t (r i) := map_sum (baseScalarHom f t) r s
def mulFam {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (τ : Fin m → Sec f 𝓛 t) : Fin m → Sec f 𝓛 t :=
  fun j => ∑ i, baseScalar f t (M i j) • τ i

theorem mulFam_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (τ : Fin m → Sec f 𝓛 t) (j : Fin m) :
    mulFam f 𝓛 t M τ j = ∑ i, baseScalar f t (M i j) • τ i := rfl

theorem mulFam_mul {m : ℕ} (M M' : Matrix (Fin m) (Fin m) R) (τ : Fin m → Sec f 𝓛 t) :
    mulFam f 𝓛 t (M * M') τ = mulFam f 𝓛 t M' (mulFam f 𝓛 t M τ) := by
  funext j
  simp only [mulFam_apply, Matrix.mul_apply, baseScalar_sum, baseScalar_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

def actHom (θ : ThetaPt f L 𝓛 t) : Sec f 𝓛 t →+ Sec f 𝓛 t where
  toFun := θ.act
  map_zero' := by
    have h := (ThetaPt.act_add_and_act_baseScalar_smul f L 𝓛 t θ).1 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' := (ThetaPt.act_add_and_act_baseScalar_smul f L 𝓛 t θ).1

@[scoped simp] theorem actHom_apply (θ : ThetaPt f L 𝓛 t) (s : Sec f 𝓛 t) : actHom f L 𝓛 t θ s = θ.act s := rfl

theorem act_smul' (θ : ThetaPt f L 𝓛 t) (r : R) (s : Sec f 𝓛 t) :
    θ.act (baseScalar f t r • s) = baseScalar f t r • θ.act s :=
  (ThetaPt.act_add_and_act_baseScalar_smul f L 𝓛 t θ).2 r s

theorem act_mulFam {m : ℕ} (θ : ThetaPt f L 𝓛 t) (M : Matrix (Fin m) (Fin m) R) (τ : Fin m → Sec f 𝓛 t) (j : Fin m) :
    θ.act (mulFam f 𝓛 t M τ j) = mulFam f 𝓛 t M (fun i => θ.act (τ i)) j := by
  rw [mulFam_apply, mulFam_apply, ← actHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [actHom_apply, act_smul']

end MulFam

end SchrodingerRepresentation.ReframeThetaAdapted
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation"

namespace SchrodingerRepresentation
namespace ReframeThetaAdapted

section Schrod

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
  {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (ω : R) {n : ℕ} (e : Fin n ≃ ThetaLevel.LevelGroupAuxType δ)

theorem mulFam_schrodMat_theta (h : ThetaLevel.LevelGroupAuxType δ) (τ : Fin n → Sec f 𝓛 t) (j : Fin n) :
    mulFam f 𝓛 t (ThetaLevel.schrodMat δ d R ω e (ThetaLevel.Heis.theta h)) τ j = τ (e.symm (e j + h)) := by
  rw [mulFam_apply, Finset.sum_eq_single (e.symm (e j + h))]
  · rw [ThetaLevel.schrodMat_apply]
    simp only [ThetaLevel.Heis.theta_h, ThetaLevel.Heis.theta_a, ThetaLevel.Heis.theta_k, Equiv.apply_symm_apply,
      ite_true, ThetaLevel.pair_zero_left, add_zero, ThetaLevel.omegaPow_zero, baseScalar_one, one_smul]
  · intro i _ hi
    rw [ThetaLevel.schrodMat_apply, ite_eq_right, baseScalar_zero, zero_smul]
    intro hei
    exact hi (e.injective (by rw [Equiv.apply_symm_apply]; exact hei))
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem mulFam_schrodMat_eta (k : ThetaLevel.LevelGroupAuxType δ) (τ : Fin n → Sec f 𝓛 t) (j : Fin n) :
    mulFam f 𝓛 t (ThetaLevel.schrodMat δ d R ω e (ThetaLevel.Heis.eta k)) τ j =
      baseScalar f t (ThetaLevel.omegaPow d R ω (ThetaLevel.pair δ d k (e j))) • τ j := by
  rw [mulFam_apply, Finset.sum_eq_single j]
  · rw [ThetaLevel.schrodMat_apply]
    simp only [ThetaLevel.Heis.eta_h, ThetaLevel.Heis.eta_a, ThetaLevel.Heis.eta_k, add_zero, ite_true, zero_add]
  · intro i _ hi
    rw [ThetaLevel.schrodMat_apply, ite_eq_right, baseScalar_zero, zero_smul]
    simp only [ThetaLevel.Heis.eta_h, add_zero]
    exact fun hei => hi (e.injective hei)
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem act_sigma_eq_mulFam (hω : ω ^ (2 * d) = 1) (F : SchrodingerFrame f L 𝓛 t δ) (z : ThetaLevel.Heis δ d)
    (χ : AddChar (ThetaLevel.LevelGroupAuxType δ) R) (hχ : ∀ y, χ y = ThetaLevel.thetaChar δ d R ω z.k y)
    (c : Rˣ) (hc : (c : R) = ThetaLevel.omegaPow d R ω z.a) (j : Fin n) :
    (ThetaPt.ofScalar c * F.lift z.h * F.dualLift χ).act (F.σ (e j)) =
      mulFam f 𝓛 t (ThetaLevel.schrodMat δ d R ω e z) (fun i => F.σ (e i)) j := by
  rw [SchrodingerFrame.act_ofScalar_mul_lift_mul_dualLift_sigma f L 𝓛 t δ d ω hω F z χ hχ c hc (e j), mulFam_apply,
    Finset.sum_eq_single (e.symm (e j + z.h))]
  · rw [ThetaLevel.schrodMat_apply, Equiv.apply_symm_apply, ite_eq_left rfl]
  · intro i _ hi
    rw [ThetaLevel.schrodMat_apply, ite_eq_right, baseScalar_zero, zero_smul]
    intro hei
    exact hi (e.injective (by rw [Equiv.apply_symm_apply]; exact hei))
  · intro hh; exact absurd (Finset.mem_univ _) hh

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem map_omegaPow {B : Type} [CommRing B] (φ : B →+* R) (ωB : B) (a : ZMod (2 * d)) :
    φ (ThetaLevel.omegaPow d B ωB a) = ThetaLevel.omegaPow d R (φ ωB) a := by
  simp [ThetaLevel.omegaPow, map_pow]

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem schrodMat_map {B : Type} [CommRing B] (φ : B →+* R) (ωB : B) (z : ThetaLevel.Heis δ d) :
    (ThetaLevel.schrodMat δ d B ωB e z).map φ = ThetaLevel.schrodMat δ d R (φ ωB) e z := by
  ext i j
  rw [Matrix.map_apply, ThetaLevel.schrodMat_apply, ThetaLevel.schrodMat_apply]
  split_ifs <;> simp [map_omegaPow]

end Schrod
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

section Pairing

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (N : ℕ) {R : Type} [CommRing R]

theorem pow_eq_pow_mod {M : Type} [Monoid M] (x : M) {m : ℕ} (hx : x ^ m = 1) (a : ℕ) : x ^ a = x ^ (a % m) := by
  conv_lhs => rw [← Nat.mod_add_div a m, pow_add, pow_mul, hx, one_pow, mul_one]

theorem exists_forall_pow_eq_omegaPow_pair (hδd : ∏ i, δ i = N + 1) (ζ ω : R) (hζ : ζ ^ (N + 1) = 1) (hω : ω ^ 2 = ζ)
    (c : ThetaLevel.LevelGroupAuxType δ →+ ZMod (N + 1)) :
    ∃ k : ThetaLevel.LevelGroupAuxType δ, ∀ y : ThetaLevel.LevelGroupAuxType δ,
      ζ ^ (c y).val = ThetaLevel.omegaPow (N + 1) R ω (ThetaLevel.pair δ (N + 1) k y) := by
  classical
  have hdvd : ∀ i, δ i ∣ N + 1 := fun i => hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i)
  have hqmul : ∀ i, δ i * ((N + 1) / δ i) = N + 1 := fun i => Nat.mul_div_cancel' (hdvd i)

  have hsingle : ∀ (i : Fin g) (x : ZMod (δ i)),
      (Pi.single i x : ThetaLevel.LevelGroupAuxType δ) = x.val • (Pi.single i (1 : ZMod (δ i)) : ThetaLevel.LevelGroupAuxType δ) := by
    intro i x
    ext j
    rw [Pi.smul_apply]
    by_cases hj : j = i
    · subst hj; simp [nsmul_eq_mul]
    · simp [hj]

  have hqdvd : ∀ i, (N + 1) / δ i ∣ (c (Pi.single i 1)).val := by
    intro i
    have hz : (δ i : ℕ) • (Pi.single i (1 : ZMod (δ i)) : ThetaLevel.LevelGroupAuxType δ) = 0 := by
      ext j
      rw [Pi.smul_apply, Pi.zero_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have h0 : ((δ i * (c (Pi.single i 1)).val : ℕ) : ZMod (N + 1)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, ← map_nsmul, hz, map_zero]
    rw [ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    refine ⟨m, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne (δ i))) ?_⟩
    rw [hm, ← mul_assoc, hqmul i]
  refine ⟨fun i => (((c (Pi.single i 1)).val / ((N + 1) / δ i) : ℕ) : ZMod (δ i)), fun y => ?_⟩
  have hcy : c y = ((∑ i, (c (Pi.single i 1)).val * (y i).val : ℕ) : ZMod (N + 1)) := by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsingle i (y i), map_nsmul, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  have hpair : ThetaLevel.pair δ (N + 1) (fun i => (((c (Pi.single i 1)).val / ((N + 1) / δ i) : ℕ) : ZMod (δ i))) y =
      ((2 * ∑ i, (c (Pi.single i 1)).val * (y i).val : ℕ) : ZMod (2 * (N + 1))) := by
    rw [ThetaLevel.pair, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy : (y i : ZMod (δ i)) = (((y i).val : ℕ) : ZMod (δ i)) := (ZMod.natCast_zmod_val _).symm
    conv_lhs => rw [hy, ← Nat.cast_mul, ThetaLevel.iota_natCast δ (N + 1) i (Dvd.dvd.mul_left (hdvd i) 2), ← Nat.cast_mul]
    congr 1
    rw [Nat.mul_div_assoc 2 (hdvd i), mul_assoc, ← mul_assoc ((N + 1) / δ i), Nat.mul_div_cancel' (hqdvd i)]
  rw [hcy, hpair, ZMod.val_natCast, ← pow_eq_pow_mod ζ hζ,
    ThetaLevel.omegaPow_natCast (N + 1) R ω (by rw [pow_mul, hω, hζ]), pow_mul, hω]

end Pairing
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

end SchrodingerRepresentation.ReframeThetaAdapted
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

namespace SchrodingerRepresentation
namespace ReframeThetaAdapted

section Framed

variable {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)

def structureSection (r : S) : Γ(X.A, ⊤) := (X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom r)

theorem appLE_top_eq_appTop : X.f.appLE ⊤ ⊤ le_top = X.f.appTop := (Scheme.Hom.app_eq_appLE X.f).symm

def pullbackGlobalSection (s : Γ(X.pol, ⊤)) : Sec X.f X.pol (𝟙 (Spec (CommRingCat.of S))) :=
  Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) s

theorem fst_app_structureSection (r : S) :
    (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))).app ⊤ (structureSection X r) =
      baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) r := by
  unfold baseScalar structureSection
  rw [appLE_top_eq_appTop]
  have hc : pullback.snd X.f (𝟙 (Spec (CommRingCat.of S))) = pullback.fst X.f (𝟙 _) ≫ X.f := by
    rw [pullback.condition, Category.comp_id]
  rw [hc, Scheme.Hom.comp_appTop]
  rfl

theorem pullbackGlobalSection_smul (r : S) (s : Γ(X.pol, ⊤)) :
    pullbackGlobalSection X (structureSection X r • s) = baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) r • pullbackGlobalSection X s := by
  have h : pullbackGlobalSection X (structureSection X r • s) =
      (((pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))).app ⊤ (structureSection X r)) •
        (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) s) :
          Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
            (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤)) :=
    Scheme.Modules.pullbackLocalSection_smul _ _ _
  rw [h, fst_app_structureSection]
  rfl

theorem pullbackGlobalSection_sum {m : ℕ} (s : Fin m → Γ(X.pol, ⊤)) : pullbackGlobalSection X (∑ j, s j) = ∑ j, pullbackGlobalSection X (s j) :=
  Scheme.Modules.pullbackLocalSection_sum _ _ _

theorem pullbackGlobalSection_sum_structureSection_smul {m : ℕ} (c : Fin m → S) (s : Fin m → Γ(X.pol, ⊤)) :
    pullbackGlobalSection X (∑ j, structureSection X (c j) • s j) = ∑ j, baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (c j) • pullbackGlobalSection X (s j) := by
  rw [pullbackGlobalSection_sum]
  exact Finset.sum_congr rfl fun j _ => pullbackGlobalSection_smul X (c j) (s j)

end Framed
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

section Coeff

variable {S : Type} [CommRing S] {ι : Type} [Fintype ι] {m : ℕ} (e : Fin m ≃ ι)

def coeffMap (T : Matrix (Fin m) (Fin m) S) (c : ι → S) : ι → S :=
  fun x => ∑ y, T (e.symm x) (e.symm y) * c y

theorem coeffMap_apply (T : Matrix (Fin m) (Fin m) S) (c : ι → S) (x : ι) :
    coeffMap e T c x = ∑ y, T (e.symm x) (e.symm y) * c y := rfl

theorem coeffMap_mul (T T' : Matrix (Fin m) (Fin m) S) (c : ι → S) :
    coeffMap e (T * T') c = coeffMap e T (coeffMap e T' c) := by
  funext x
  simp only [coeffMap_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp e.symm (fun l => ∑ y, T (e.symm x) l * T' l (e.symm y) * c y)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem coeffMap_one (c : ι → S) : coeffMap e 1 c = c := by
  funext x
  rw [coeffMap_apply, Finset.sum_eq_single x]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    rw [Matrix.one_apply_ne (fun h => hy (e.symm.injective h).symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coeffMap_bijective (T : Matrix (Fin m) (Fin m) S) (hT : IsUnit T) : Function.Bijective (coeffMap e T) := by
  obtain ⟨u, rfl⟩ := hT
  refine Function.bijective_iff_has_inverse.mpr ⟨coeffMap e (↑u⁻¹ : Matrix (Fin m) (Fin m) S), fun c => ?_, fun c => ?_⟩
  · show coeffMap e (↑u⁻¹) (coeffMap e (↑u) c) = c
    rw [← coeffMap_mul, Units.inv_mul, coeffMap_one]
  · show coeffMap e (↑u) (coeffMap e (↑u⁻¹) c) = c
    rw [← coeffMap_mul, Units.mul_inv, coeffMap_one]

end Coeff
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

end SchrodingerRepresentation.ReframeThetaAdapted
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

namespace SchrodingerRepresentation
namespace ReframeThetaAdapted

section Chars

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] {R : Type} [CommRing R] (ω : R)

def chi (hω : ω ^ (2 * d) = 1) (k : ThetaLevel.LevelGroupAuxType δ) : AddChar (ThetaLevel.LevelGroupAuxType δ) R where
  toFun := ThetaLevel.thetaChar δ d R ω k
  map_zero_eq_one' := by simp [ThetaLevel.thetaChar, ThetaLevel.pair_zero_right, ThetaLevel.omegaPow_zero]
  map_add_eq_mul' a b := by
    simp [ThetaLevel.thetaChar, ThetaLevel.pair_add_right, ThetaLevel.omegaPow_add d R ω hω]

@[scoped simp] theorem chi_apply (hω : ω ^ (2 * d) = 1) (k y : ThetaLevel.LevelGroupAuxType δ) :
    chi δ d ω hω k y = ThetaLevel.thetaChar δ d R ω k y := rfl

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem isUnit_omegaPow (hω : ω ^ (2 * d) = 1) (hd : 2 * d ≠ 0) (a : ZMod (2 * d)) :
    IsUnit (ThetaLevel.omegaPow d R ω a) := by
  unfold ThetaLevel.omegaPow
  exact (IsUnit.of_pow_eq_one hω hd).pow _

end Chars
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

end SchrodingerRepresentation.ReframeThetaAdapted
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"

open SchrodingerRepresentation.ReframeThetaAdapted in
theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S) (γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
    (X X' : FramedPolarisedAbelianScheme g N n S)
    (hre : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map φB) X') (hX : X.IsThetaAdapted δ e) :
    X'.IsThetaAdapted δ e := by
  classical
  obtain ⟨P', h₁, h₂, rfl, hσ⟩ := hre
  obtain ⟨F, hF⟩ := hX

  have hF' : ∀ i, F.σ (e i) = pullbackGlobalSection X (X.frame.σ i) := hF
  set T : Matrix (Fin (N + 1)) (Fin (N + 1)) B := ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1 with hTdef
  have hσ' : ∀ i, pullbackGlobalSection X (P'.σ i) = ∑ j, baseScalar X.f (𝟙 _) (φB (T j i)) • F.σ (e j) := by
    intro i
    rw [hσ i]
    change pullbackGlobalSection X (∑ j, structureSection X (((Matrix.transpose T).map φB) i j) • X.frame.σ j) = _
    rw [pullbackGlobalSection_sum_structureSection_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hF' j, Matrix.map_apply, Matrix.transpose_apply]

  have hωS2 : φB ω ^ 2 = φB ζ := by rw [← map_pow, hω]
  have hζS : φB ζ ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hωS : φB ω ^ (2 * (N + 1)) = 1 := by rw [pow_mul, hωS2, hζS]
  have hζuS : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - φB ζ ^ j) := by
    intro j hj hj'
    have := (hζu j hj hj').map φB
    rwa [map_sub, map_one, map_pow] at this
  have h2d : 2 * (N + 1) ≠ 0 := by omega
  by_cases hT : ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e ((γ)⁻¹).1 U
  swap
  ·
    have h1 : T = 1 := by rw [hTdef]; exact ThetaLevel.inter_of_not_exists δ (N + 1) B ω e _ hT
    refine ⟨F, fun i => ?_⟩
    change F.σ (e i) = pullbackGlobalSection X (P'.σ i)
    rw [hσ' i, Finset.sum_eq_single i]
    · rw [h1, Matrix.one_apply_eq, map_one, baseScalar_one, one_smul]
    · intro j _ hj; rw [h1, Matrix.one_apply_ne hj, map_zero, baseScalar_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h

  obtain ⟨hTu, hTint⟩ := (show ThetaLevel.IsIntertwiner δ (N + 1) B ω e ((γ)⁻¹).1 T from
    hTdef ▸ ThetaLevel.isIntertwiner_inter δ (N + 1) B ω e _ hT)
  set TS : Matrix (Fin (N + 1)) (Fin (N + 1)) S := T.map φB with hTS
  have hTSu : IsUnit TS := by rw [hTS]; exact hTu.map (RingHom.mapMatrix φB : Matrix _ _ B →+* Matrix _ _ S)
  have hTSint : ∀ z, TS * ThetaLevel.schrodMat δ (N + 1) S (φB ω) e z =
      ThetaLevel.schrodMat δ (N + 1) S (φB ω) e (((γ)⁻¹).1 z) * TS := by
    intro z
    have := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) B => M.map φB) (hTint z)
    simpa only [Matrix.map_mul, schrodMat_map, hTS] using this

  set τ : Fin (N + 1) → Sec X.f X.pol (𝟙 (Spec (CommRingCat.of S))) := fun i => F.σ (e i) with hτ
  set σfin : Fin (N + 1) → Sec X.f X.pol (𝟙 (Spec (CommRingCat.of S))) := mulFam X.f X.pol (𝟙 _) TS τ with hσfin
  set σ' : ThetaLevel.LevelGroupAuxType δ → Sec X.f X.pol (𝟙 (Spec (CommRingCat.of S))) := fun y => σfin (e.symm y) with hσ'def

  set Θ : ThetaLevel.Heis δ (N + 1) → ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))) := fun w =>
    ThetaPt.ofScalar (isUnit_omegaPow (N + 1) (φB ω) hωS h2d w.a).unit * F.lift w.h *
      F.dualLift (chi δ (N + 1) (φB ω) hωS w.k) with hΘ

  have key : ∀ (z : ThetaLevel.Heis δ (N + 1)) (j : Fin (N + 1)),
      (Θ (((γ)⁻¹).1 z)).act (σfin j) = mulFam X.f X.pol (𝟙 _) (ThetaLevel.schrodMat δ (N + 1) S (φB ω) e z) σfin j := by
    intro z j
    rw [hσfin, act_mulFam]
    have hact : (fun i => (Θ (((γ)⁻¹).1 z)).act (τ i)) =
        mulFam X.f X.pol (𝟙 _) (ThetaLevel.schrodMat δ (N + 1) S (φB ω) e (((γ)⁻¹).1 z)) τ := by
      funext i
      rw [hτ, hΘ]
      exact act_sigma_eq_mulFam X.f X.L X.pol (𝟙 _) δ (N + 1) (φB ω) e hωS F (((γ)⁻¹).1 z)
        (chi δ (N + 1) (φB ω) hωS (((γ)⁻¹).1 z).k) (fun y => rfl) _ (IsUnit.unit_spec _) i
    rw [hact, ← mulFam_mul, ← hTSint z, mulFam_mul]

  have lift_act' : ∀ h y, (Θ (((γ)⁻¹).1 (ThetaLevel.Heis.theta h))).act (σ' y) = σ' (h + y) := by
    intro h y
    rw [hσ'def]
    change (Θ (((γ)⁻¹).1 (ThetaLevel.Heis.theta h))).act (σfin (e.symm y)) = σfin (e.symm (h + y))
    rw [key, mulFam_schrodMat_theta, Equiv.apply_symm_apply, add_comm y h]

  obtain ⟨kk, hkk⟩ : ∃ kk : (ThetaLevel.LevelGroupAuxType δ →+ ZMod (N + 1)) → ThetaLevel.LevelGroupAuxType δ,
      ∀ c y, φB ζ ^ (c y).val = ThetaLevel.omegaPow (N + 1) S (φB ω) (ThetaLevel.pair δ (N + 1) (kk c) y) :=
    ⟨fun c => (exists_forall_pow_eq_omegaPow_pair δ N hδd (φB ζ) (φB ω) hζS hωS2 c).choose,
      fun c => (exists_forall_pow_eq_omegaPow_pair δ N hδd (φB ζ) (φB ω) hζS hωS2 c).choose_spec⟩
  have hη : ∀ (c : ThetaLevel.LevelGroupAuxType δ →+ ZMod (N + 1)) (y : ThetaLevel.LevelGroupAuxType δ),
      (Θ (((γ)⁻¹).1 (ThetaLevel.Heis.eta (kk c)))).act (σ' y) = baseScalar X.f (𝟙 _) (φB ζ ^ (c y).val) • σ' y := by
    intro c y
    rw [hσ'def]
    change (Θ (((γ)⁻¹).1 (ThetaLevel.Heis.eta (kk c)))).act (σfin (e.symm y)) = _ • σfin (e.symm y)
    rw [key, mulFam_schrodMat_eta, Equiv.apply_symm_apply, hkk]

  have hdual := fun χ => ThetaPt.exists_forall_act_eq_baseScalar_addChar_smul_of_forall_addMonoidHom
    X.f X.L X.pol (𝟙 _) N (φB ζ) hζS hζuS δ e σ' (fun c => Θ (((γ)⁻¹).1 (ThetaLevel.Heis.eta (kk c)))) hη χ

  have basis' : Function.Bijective fun cv : ThetaLevel.LevelGroupAuxType δ → S => ∑ y, baseScalar X.f (𝟙 _) (cv y) • σ' y := by
    have hcomb : (fun cv : ThetaLevel.LevelGroupAuxType δ → S => ∑ y, baseScalar X.f (𝟙 _) (cv y) • σ' y) =
        (fun cv : ThetaLevel.LevelGroupAuxType δ → S => ∑ x, baseScalar X.f (𝟙 _) (cv x) • F.σ x) ∘ coeffMap e TS := by
      funext cv
      simp only [Function.comp_apply]
      rw [hσ'def]
      change ∑ y, baseScalar X.f (𝟙 _) (cv y) • σfin (e.symm y) = ∑ x, baseScalar X.f (𝟙 _) (coeffMap e TS cv x) • F.σ x
      simp only [hσfin, mulFam_apply, hτ, coeffMap_apply, Finset.smul_sum, smul_smul, baseScalar_sum, baseScalar_mul,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      rw [← Equiv.sum_comp e (fun x => ∑ y, (baseScalar X.f (𝟙 _) (TS (e.symm x) (e.symm y)) *
        baseScalar X.f (𝟙 _) (cv y)) • F.σ x)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Equiv.symm_apply_apply, mul_comm]
    rw [hcomb]
    exact F.basis.comp (coeffMap_bijective e TS hTSu)

  refine ⟨⟨σ', basis', fun h => Θ (((γ)⁻¹).1 (ThetaLevel.Heis.theta h)), fun χ => (hdual χ).choose, lift_act',
    fun χ y => (hdual χ).choose_spec y⟩, fun i => ?_⟩
  change σ' (e i) = pullbackGlobalSection X (P'.σ i)
  rw [hσ' i, hσ'def]
  change σfin (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply, hσfin, mulFam_apply]
  rfl

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.SchrodingerRepresentation.ReframeThetaAdapted"
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_isChangeOfFrame_inter
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S) (γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
    (X X' : FramedPolarisedAbelianScheme g N n S)
    (hre : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map φB) X') (hX : X.IsThetaAdapted δ e) :
    X'.IsThetaAdapted δ e := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_of_isReframe_inter.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isReframe_inter_one


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S)
    (X X' : FramedPolarisedAbelianScheme g N n S)
    (hre : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((1 : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))⁻¹).1)).map φB) X') :
    FramedPolarisedAbelianScheme.Iso X' X := by
  classical
  have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩

  have hγ : ((1 : ThetaLevel.Heis.Gam (δ := δ) (d := N + 1))⁻¹).1 = (1 : MulAut (ThetaLevel.Heis δ (N + 1))) := by
    rw [inv_one]; rfl
  obtain ⟨c, hcU, hc⟩ : ∃ c : B, IsUnit c ∧
      ThetaLevel.inter δ (N + 1) B ω e (1 : MulAut (ThetaLevel.Heis δ (N + 1))) =
        c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) B) := by
    by_cases hU : ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e 1 U
    · have hI := ThetaLevel.isIntertwiner_inter δ (N + 1) B ω e 1 hU
      obtain ⟨c, hc⟩ := ThetaLevel.exists_eq_smul_one_of_forall_mul_schrodMat_eq_schrodMat_mul δ (N + 1) hδd B ζ ω hζ
        hζu hω e (ThetaLevel.inter δ (N + 1) B ω e 1) (fun z => by simpa using hI.2 z)
      refine ⟨c, ?_, hc⟩
      have hu := hI.1
      rw [hc, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hu
      exact (isUnit_pow_iff (Nat.succ_ne_zero N)).mp hu
    · exact ⟨1, isUnit_one, by rw [ThetaLevel.inter_of_not_exists δ (N + 1) B ω e 1 hU, one_smul]⟩

  obtain ⟨P', h₁, h₂, rfl, hσ⟩ := hre
  rw [hγ, hc] at hσ
  set u : Γ(X.A, ⊤) := (X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (φB c)) with hu
  have huU : IsUnit u := by
    rw [hu]
    exact ((hcU.map φB).map _).map _
  have hσ' : ∀ i : Fin (N + 1), P'.σ i = u • X.frame.σ i := by
    intro i
    rw [hσ i, Finset.sum_eq_single i]
    · congr 1
      simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, hu]
    · intro j _ hj
      have : (((c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) B)).transpose).map φB) i j = 0 := by
        simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne' hj]
      rw [this, map_zero, map_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h

  have htp : P'.toProj = X.frame.toProj :=
    Scheme.Modules.ProjPresentation.toProj_eq_of_sigma_eq_smul X.frame P' u huU hσ'

  refine FramedPolarisedAbelianScheme.iso_of_iso_comp_toProj_eq_of_one_comp_toProj_eq_of_forall_comp_toProj_eq
    ⟨X.toPolarisedAbelianScheme, P', h₁, h₂⟩ X (Iso.refl _) (Category.id_comp _) ?_ ?_ ?_
  · show 𝟙 _ ≫ X.frame.toProj = P'.toProj
    rw [Category.id_comp, htp]
  · show (X.L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ P'.toProj = (X.L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ X.frame.toProj
    rw [htp]
  · intro i
    show (X.P i).1 ≫ P'.toProj = (X.P i).1 ≫ X.frame.toProj
    rw [htp]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isReframe_inter_one
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_isChangeOfFrame_inter_one
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S)
    (X X' : FramedPolarisedAbelianScheme g N n S)
    (hre : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((1 : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))⁻¹).1)).map φB) X') :
    FramedPolarisedAbelianScheme.Iso X' X := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isReframe_inter_one.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isReframe_inter_mul


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

universe u

namespace ScaledProjPresentation

open AlgebraicGeometry.Scheme.Modules

noncomputable def smulPresentation {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules}
    {f : X ⟶ Spec (CommRingCat.of R)} {N : ℕ}
    (P : M.ProjPresentation f N) (c : Γ(X, ⊤)) (hc : IsUnit c) : M.ProjPresentation f N where
  σ := fun i => c • P.σ i
  toProj := P.toProj
  toProj_π := P.toProj_π
  frame := fun i V hV => by
    have key : (fun g : Γ(X, V) => g • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c • P.σ i)) =
        (fun g : Γ(X, V) => g • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (P.σ i)) ∘
          (fun g : Γ(X, V) => g * X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c) := by
      funext g
      simp only [Function.comp_apply, Scheme.Modules.map_smul, smul_smul]
    rw [key]
    exact (P.frame i V hV).comp
      (Units.mulRight (hc.map (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom).unit).bijective
  app_ratio_smul := fun i j => by
    rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, smul_comm, P.app_ratio_smul i j]

end ScaledProjPresentation

namespace ReframeIsoProduct

open AlgebraicGeometry.FramedPolarisedAbelianScheme

theorem iso_mk_mk_of_toProj_eq {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (P : Scheme.Modules.ProjPresentation X.pol X.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis X.f X.pol P.σ)
    (P' : Scheme.Modules.ProjPresentation X.pol X.f N) (h₁' : IsClosedImmersion P'.toProj)
    (h₂' : Scheme.Modules.IsSectionBasis X.f X.pol P'.σ) (h : P.toProj = P'.toProj) :
    FramedPolarisedAbelianScheme.Iso (⟨X.toPolarisedAbelianScheme, P, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n S)
      ⟨X.toPolarisedAbelianScheme, P', h₁', h₂'⟩ := by
  refine ⟨Iso.refl _, Category.id_comp _, ?_, ?_, ?_, ?_⟩
  · change 𝟙 _ ≫ P'.toProj = P.toProj
    rw [Category.id_comp, h]
  · intro T t x y
    change (X.L.mul t x y).1 ≫ 𝟙 _ = (X.L.mul t ⟨x.1 ≫ 𝟙 _, _⟩ ⟨y.1 ≫ 𝟙 _, _⟩).1
    rw [Category.comp_id]
    congr 1
  · intro i
    exact Category.comp_id _
  · intro s
    refine ⟨⊤, trivial, ⟨?_⟩⟩
    exact (Scheme.Modules.pullback (X.f ⁻¹ᵁ ⊤).ι).mapIso ((Scheme.Modules.pullbackId X.A).app X.pol)

noncomputable def ψ {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) : S →+* Γ(X.A, ⊤) :=
  (X.f.appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom

theorem sum_smul_sum_smul {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (A C : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (σ : Fin (N + 1) → Γ(X.pol, ⊤)) (i : Fin (N + 1)) :
    ∑ j, ψ X (A i j) • ∑ k, ψ X (C j k) • σ k = ∑ k, ψ X ((A * C) i k) • σ k := by
  simp only [Finset.smul_sum, smul_smul, ← map_mul, Matrix.mul_apply, map_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

end ReframeIsoProduct

open AlgebraicGeometry.ThetaLevel ReframeIsoProduct in
theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S) (γ γ' : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
    (X X₁ X₂ X₃ : FramedPolarisedAbelianScheme g N n S)
    (h₁ : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ * γ')⁻¹).1)).map φB) X₁)
    (h₂ : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ')⁻¹).1)).map φB) X₂) (h₃ : X₂.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map φB) X₃) :
    FramedPolarisedAbelianScheme.Iso X₁ X₃ := by
  classical

  set a : MulAut (Heis δ (N + 1)) := (γ⁻¹).1 with ha
  set b : MulAut (Heis δ (N + 1)) := (γ'⁻¹).1 with hb
  have hba : ((γ * γ')⁻¹).1 = b * a := by rw [mul_inv_rev]; rfl
  rw [hba] at h₁
  set Ia := inter δ (N + 1) B ω e a with hIa
  set Ib := inter δ (N + 1) B ω e b with hIb
  set Iba := inter δ (N + 1) B ω e (b * a) with hIba

  obtain ⟨hau, haz⟩ := isIntertwiner_inter δ (N + 1) B ω e a
    (exists_isIntertwiner_of_mem_gam δ (N + 1) hδd B hd ζ ω hζ hζu hω e a (γ⁻¹).2)
  obtain ⟨hbu, hbz⟩ := isIntertwiner_inter δ (N + 1) B ω e b
    (exists_isIntertwiner_of_mem_gam δ (N + 1) hδd B hd ζ ω hζ hζu hω e b (γ'⁻¹).2)
  obtain ⟨hbau, hbaz⟩ := isIntertwiner_inter δ (N + 1) B ω e (b * a)
    (exists_isIntertwiner_of_mem_gam δ (N + 1) hδd B hd ζ ω hζ hζu hω e (b * a) (γ'⁻¹ * γ⁻¹).2)

  have hT : ∀ z, (Ib * Ia) * schrodMat δ (N + 1) B ω e z = schrodMat δ (N + 1) B ω e ((b * a) z) * (Ib * Ia) := by
    intro z
    rw [Matrix.mul_assoc, haz, ← Matrix.mul_assoc, hbz, MulAut.mul_apply, Matrix.mul_assoc]
  have hTu : IsUnit (Ib * Ia) := hbu.mul hau

  obtain ⟨Ti, hTi₁, hTi₂, hTiu⟩ : ∃ Ti : Matrix (Fin (N + 1)) (Fin (N + 1)) B,
      Ti * (Ib * Ia) = 1 ∧ (Ib * Ia) * Ti = 1 ∧ IsUnit Ti := by
    refine ⟨((hTu.unit⁻¹ : (Matrix (Fin (N + 1)) (Fin (N + 1)) B)ˣ) : Matrix (Fin (N + 1)) (Fin (N + 1)) B), ?_, ?_,
      Units.isUnit _⟩
    · have h := hTu.unit.inv_mul
      rwa [hTu.unit_spec] at h
    · have h := hTu.unit.mul_inv
      rwa [hTu.unit_spec] at h

  have hD : ∀ z, (Ti * Iba) * schrodMat δ (N + 1) B ω e z = schrodMat δ (N + 1) B ω e z * (Ti * Iba) := by
    intro z
    have hinv : Ti * schrodMat δ (N + 1) B ω e ((b * a) z) = schrodMat δ (N + 1) B ω e z * Ti := by
      have e1 : Ti * schrodMat δ (N + 1) B ω e ((b * a) z) =
          Ti * schrodMat δ (N + 1) B ω e ((b * a) z) * ((Ib * Ia) * Ti) := by rw [hTi₂, mul_one]
      have e2 : Ti * schrodMat δ (N + 1) B ω e ((b * a) z) * ((Ib * Ia) * Ti) =
          Ti * ((Ib * Ia) * schrodMat δ (N + 1) B ω e z) * Ti := by
        rw [hT z]; simp only [mul_assoc]
      have e3 : Ti * ((Ib * Ia) * schrodMat δ (N + 1) B ω e z) * Ti = schrodMat δ (N + 1) B ω e z * Ti := by
        rw [← mul_assoc Ti, hTi₁, one_mul]
      rw [e1, e2, e3]
    rw [mul_assoc, hbaz, ← mul_assoc, hinv, mul_assoc]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_forall_mul_schrodMat_eq_schrodMat_mul δ (N + 1) hδd B ζ ω hζ hζu hω e
    (Ti * Iba) hD

  have hIba : Iba = c • (Ib * Ia) := by
    calc Iba = ((Ib * Ia) * Ti) * Iba := by rw [hTi₂, one_mul]
      _ = (Ib * Ia) * (c • 1) := by rw [mul_assoc, hc]
      _ = c • (Ib * Ia) := by rw [Matrix.mul_smul, mul_one]
  have hcu : IsUnit c := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hTiu.mul hbau)
    rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    exact isUnit_pow_succ_iff.mp hdet

  obtain ⟨P₁, hP₁, hP₁', rfl, hσ₁⟩ := h₁
  obtain ⟨P₂, hP₂, hP₂', rfl, hσ₂⟩ := h₂
  obtain ⟨P₃, hP₃, hP₃', rfl, hσ₃⟩ := h₃

  set u : Γ(X.A, ⊤) := ψ X (φB c) with hu
  have huu : IsUnit u := (hcu.map φB).map (ψ X)
  have hentry : ∀ i k, ((Matrix.transpose Iba).map φB) i k =
      φB c * (((Matrix.transpose Ia).map φB) * ((Matrix.transpose Ib).map φB)) i k := by
    intro i k
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply, hIba, Matrix.smul_apply, smul_eq_mul,
      map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hσ₃' : ∀ i, P₃.σ i = ∑ k, ψ X ((((Matrix.transpose Ia).map φB) * ((Matrix.transpose Ib).map φB)) i k) • X.frame.σ k := by
    intro i
    rw [hσ₃ i]
    change ∑ j, ψ X _ • P₂.σ j = _
    simp_rw [hσ₂]
    change ∑ j, ψ X _ • ∑ k, ψ X _ • X.frame.σ k = _
    exact sum_smul_sum_smul X _ _ X.frame.σ i
  have hσ' : ∀ i, P₁.σ i = u • P₃.σ i := by
    intro i
    rw [hσ₁ i, hσ₃' i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ψ X _ • X.frame.σ k = _
    rw [hentry, map_mul, smul_smul]
  have htp : P₁.toProj = P₃.toProj :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_of_forall_sections_eq_univ P₁
      (ScaledProjPresentation.smulPresentation P₃ u huu) hσ'
  exact iso_mk_mk_of_toProj_eq X P₁ hP₁ hP₁' P₃ hP₃ hP₃' htp
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isReframe_inter_mul
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_isChangeOfFrame_inter_mul
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    {S : Type} [CommRing S] (φB : B →+* S) (γ γ' : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
    (X X₁ X₂ X₃ : FramedPolarisedAbelianScheme g N n S)
    (h₁ : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ * γ')⁻¹).1)).map φB) X₁)
    (h₂ : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ')⁻¹).1)).map φB) X₂) (h₃ : X₂.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map φB) X₃) :
    FramedPolarisedAbelianScheme.Iso X₁ X₃ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isReframe_inter_mul.solution
end
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_eq_one_of_mem_gam_of_forall_schrodMat_apply_eq


open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace SchrodingerRepresentation
namespace HeisFaithful

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B) {n : ℕ}
  (e : Fin n ≃ LevelGroupAuxType δ)

theorem exists_isUnit_one_sub_thetaChar (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) (x : LevelGroupAuxType δ) (hx : x ≠ 0) :
    ∃ k : LevelGroupAuxType δ, IsUnit (1 - omegaPow d B ω (pair δ d k x)) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext hcon)
  refine ⟨Pi.single i₀ 1, ?_⟩

  have hdvd : δ i₀ ∣ d := hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i₀)
  have hdvd2 : δ i₀ ∣ 2 * d := Dvd.dvd.mul_left hdvd 2
  have hpair : pair δ d (Pi.single i₀ 1) x = iota δ d i₀ (x i₀) := by
    rw [pair, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  obtain ⟨m, hm⟩ := hdvd

  set v : ℕ := (x i₀).val with hv
  have hvpos : 0 < v := by
    rw [hv, Nat.pos_iff_ne_zero]; exact fun h0 => hi₀ ((ZMod.val_eq_zero _).mp h0)
  have hvlt : v < δ i₀ := ZMod.val_lt _
  have hcast : (x i₀ : ZMod (δ i₀)) = ((v : ℕ) : ZMod (δ i₀)) := by rw [hv, ZMod.natCast_zmod_val]
  have hq : 2 * d / δ i₀ = 2 * m := by
    rw [hm, show 2 * (δ i₀ * m) = (2 * m) * δ i₀ by ring, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne _))]
  have hval : iota δ d i₀ (x i₀) = ((2 * (m * v) : ℕ) : ZMod (2 * d)) := by
    rw [hcast, iota_natCast δ d i₀ hdvd2, hq]; push_cast; ring
  have h2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  rw [hpair, hval, omegaPow_natCast d B ω h2d, pow_mul, hω]
  have hm0 : m ≠ 0 := by rintro rfl; exact NeZero.ne d (by rw [hm, mul_zero])
  have hmv1 : 0 < m * v := Nat.mul_pos (Nat.pos_of_ne_zero hm0) hvpos
  have hmv2 : m * v < d := by
    calc m * v < m * δ i₀ := Nat.mul_lt_mul_of_pos_left hvlt (Nat.pos_of_ne_zero hm0)
      _ = d := by rw [hm, mul_comm]
  exact hζu _ hmv1 hmv2

theorem eq_zero_of_omegaPow_eq_one [Nontrivial B] (ζ : B) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (hω : ω ^ 2 = ζ) (a : ZMod (2 * d)) (hda : (d : ZMod (2 * d)) * a = 0) (ha : omegaPow d B ω a = 1) : a = 0 := by
  have h2 : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (NeZero.ne d)⟩

  have hval : (a : ZMod (2 * d)) = ((a.val : ℕ) : ZMod (2 * d)) := (ZMod.natCast_zmod_val a).symm
  have hdvd : 2 * d ∣ d * a.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← hval]; exact hda
  obtain ⟨m, hm⟩ : 2 ∣ a.val := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    have : d * a.val = d * (2 * c) := by rw [hc]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne d)) this
  have hmlt : m < d := by
    have := ZMod.val_lt a
    omega
  have hpow : ζ ^ m = 1 := by
    rw [← hω, ← pow_mul, ← hm]; exact ha
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · rw [hval, hm, hm0]; simp
  · exfalso
    have hu := hζu m hmpos hmlt
    rw [hpow, sub_self] at hu
    exact not_isUnit_zero hu

theorem components_of_schrodMat_eq [Nontrivial B] (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ)
    (w z : Heis δ d) (hwz : schrodMat δ d B ω e w = schrodMat δ d B ω e z) :
    w.h = z.h ∧ w.k = z.k ∧ omegaPow d B ω w.a = omegaPow d B ω z.a := by
  have h2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  have hωu : IsUnit ω := IsUnit.of_pow_eq_one h2d (mul_ne_zero two_ne_zero (NeZero.ne d))
  have hunit : ∀ a : ZMod (2 * d), IsUnit (omegaPow d B ω a) := fun a => by unfold omegaPow; exact hωu.pow _

  have hent : ∀ y : LevelGroupAuxType δ,
      (if y + z.h = y + w.h then omegaPow d B ω (w.a + pair δ d w.k y) else 0) = omegaPow d B ω (z.a + pair δ d z.k y) := by
    intro y
    have := congrFun (congrFun hwz (e.symm (y + z.h))) (e.symm y)
    simpa [schrodMat_apply] using this
  have hh : w.h = z.h := by
    have h0 := hent 0
    by_contra hne
    rw [ite_eq_right (fun h' => hne (add_left_cancel h').symm)] at h0
    exact not_isUnit_zero (h0 ▸ hunit _)
  have hent' : ∀ y, omegaPow d B ω (w.a + pair δ d w.k y) = omegaPow d B ω (z.a + pair δ d z.k y) := by
    intro y; have h1 := hent y; rwa [ite_eq_left (by rw [hh])] at h1
  have ha : omegaPow d B ω w.a = omegaPow d B ω z.a := by simpa [pair_zero_right] using hent' 0
  refine ⟨hh, ?_, ha⟩

  by_contra hk
  obtain ⟨y, hy⟩ := exists_isUnit_one_sub_thetaChar δ d B ω hδd ζ hζ hζu hω (w.k - z.k) (sub_ne_zero.mpr hk)
  have hchar : omegaPow d B ω (pair δ d (w.k - z.k) y) = 1 := by
    have h1 := hent' y
    rw [omegaPow_add d B ω h2d, omegaPow_add d B ω h2d, ha] at h1
    have h2 := (hunit z.a).mul_left_cancel h1

    have h3 : omegaPow d B ω (pair δ d (w.k - z.k) y) * omegaPow d B ω (pair δ d z.k y) =
        omegaPow d B ω (pair δ d z.k y) := by
      rw [← omegaPow_add d B ω h2d, ← pair_add_left, sub_add_cancel, h2]
    exact (hunit _).mul_right_cancel (h3.trans (one_mul _).symm)
  rw [pair_comm] at hchar
  rw [hchar, sub_self] at hy
  exact not_isUnit_zero hy

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem pow_theta_like (a : ZMod (2 * d)) (h : LevelGroupAuxType δ) (m : ℕ) :
    (⟨a, h, 0⟩ : Heis δ d) ^ m = ⟨m • a, m • h, 0⟩ := by
  induction m with
  | zero => rw [pow_zero]; exact Heis.ext (by simp) (by simp) (by simp)
  | succ m ih =>
    rw [pow_succ, ih]
    exact Heis.ext (by simp [pair_zero_left, add_smul, add_comm]) (by simp [add_smul, add_comm]) (by simp)

omit [∀ i, NeZero (δ i)] [NeZero d] in
theorem pow_eta_like (a : ZMod (2 * d)) (k : LevelGroupAuxType δ) (m : ℕ) :
    (⟨a, 0, k⟩ : Heis δ d) ^ m = ⟨m • a, 0, m • k⟩ := by
  induction m with
  | zero => rw [pow_zero]; exact Heis.ext (by simp) (by simp) (by simp)
  | succ m ih =>
    rw [pow_succ, ih]
    exact Heis.ext (by simp [pair_zero_right, add_smul, add_comm]) (by simp) (by simp [add_smul, add_comm])

theorem d_nsmul_eq_zero (hδd : ∏ i, δ i = d) (h : LevelGroupAuxType δ) : d • h = 0 := by
  funext i
  have hdvd : δ i ∣ d := hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i)
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff d (δ i)).mpr hdvd, zero_mul]

end SchrodingerRepresentation.HeisFaithful

open SchrodingerRepresentation.HeisFaithful in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] [Nontrivial B] (ζ ω : B) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d) (h : ∀ z : Heis δ d, schrodMat δ d B ω e (γ z) = schrodMat δ d B ω e z) :
    γ = 1 := by
  have comp := fun z => components_of_schrodMat_eq δ d B ω e hδd ζ hζ hζu hω (γ z) z (h z)

  have hθ : ∀ x : LevelGroupAuxType δ, γ (Heis.theta x) = Heis.theta x := by
    intro x
    obtain ⟨c1, c2, c3⟩ := comp (Heis.theta x)
    simp only [Heis.theta_h, Heis.theta_k, Heis.theta_a, omegaPow_zero] at c1 c2 c3
    have hshape : γ (Heis.theta x) = ⟨(γ (Heis.theta x)).a, x, 0⟩ := Heis.ext rfl c1 c2

    have hpow : (γ (Heis.theta x)) ^ d = 1 := by
      rw [← map_pow, show Heis.theta x = (⟨0, x, 0⟩ : Heis δ d) from rfl, pow_theta_like, smul_zero,
        d_nsmul_eq_zero δ d hδd, show (⟨0, 0, 0⟩ : Heis δ d) = 1 from rfl, map_one]
    rw [hshape, pow_theta_like, d_nsmul_eq_zero δ d hδd] at hpow
    have hda : (d : ZMod (2 * d)) * (γ (Heis.theta x)).a = 0 := by
      have := congrArg Heis.a hpow
      simpa [nsmul_eq_mul] using this
    have ha0 := eq_zero_of_omegaPow_eq_one d B ω ζ hζu hω _ hda c3
    rw [hshape, ha0]; rfl

  have hη : ∀ x : LevelGroupAuxType δ, γ (Heis.eta x) = Heis.eta x := by
    intro x
    obtain ⟨c1, c2, c3⟩ := comp (Heis.eta x)
    simp only [Heis.eta_h, Heis.eta_k, Heis.eta_a, omegaPow_zero] at c1 c2 c3
    have hshape : γ (Heis.eta x) = ⟨(γ (Heis.eta x)).a, 0, x⟩ := Heis.ext rfl c1 c2
    have hpow : (γ (Heis.eta x)) ^ d = 1 := by
      rw [← map_pow, show Heis.eta x = (⟨0, 0, x⟩ : Heis δ d) from rfl, pow_eta_like, smul_zero,
        d_nsmul_eq_zero δ d hδd, show (⟨0, 0, 0⟩ : Heis δ d) = 1 from rfl, map_one]
    rw [hshape, pow_eta_like, d_nsmul_eq_zero δ d hδd] at hpow
    have hda : (d : ZMod (2 * d)) * (γ (Heis.eta x)).a = 0 := by
      have := congrArg Heis.a hpow
      simpa [nsmul_eq_mul] using this
    have ha0 := eq_zero_of_omegaPow_eq_one d B ω ζ hζu hω _ hda c3
    rw [hshape, ha0]; rfl
  refine MulEquiv.ext fun z => ?_
  show γ z = z
  conv_lhs => rw [← Heis.cen_mul_theta_mul_eta z]
  rw [map_mul, map_mul, hγ, hθ, hη, Heis.cen_mul_theta_mul_eta]
end S_AlgebraicGeometry_ThetaLevel_eq_one_of_mem_gam_of_forall_schrodMat_apply_eq
end FermatProofs
section


open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.eq_one_of_mem_gam_of_forall_schrodMat_apply_eq
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] [Nontrivial B] (ζ ω : B) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d) (h : ∀ z : Heis δ d, schrodMat δ d B ω e (γ z) = schrodMat δ d B ω e z) :
    γ = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_eq_one_of_mem_gam_of_forall_schrodMat_apply_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_eq_one_of_isReframe_inter_of_iso


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

noncomputable section

namespace ReframeActionFree

theorem schrodMat_map {g : ℕ} (δ : Fin g → ℕ) (d : ℕ) {B S : Type} [CommRing B] [CommRing S] (φ : B →+* S) (ω : B)
    {n : ℕ} (e : Fin n ≃ ThetaLevel.LevelGroupAuxType δ) (z : ThetaLevel.Heis δ d) :
    (ThetaLevel.schrodMat δ d B ω e z).map φ = ThetaLevel.schrodMat δ d S (φ ω) e z := by
  ext i j
  simp only [Matrix.map_apply, ThetaLevel.schrodMat_apply, ThetaLevel.omegaPow]
  split_ifs
  · rw [map_pow]
  · rw [map_zero]

end ReframeActionFree

end

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : B))
    (hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] [Nontrivial S] (φB : B →+* S) (γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
    (X X' : FramedPolarisedAbelianScheme g N n S) (hX : X.IsThetaAdapted δ e)
    (hre : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map φB) X') (hiso : FramedPolarisedAbelianScheme.Iso X' X) :
    γ = 1 := by
  classical

  obtain ⟨P', h₁, h₂, rfl, hσ'⟩ := hre

  obtain ⟨eI, he, hproj, hmul, hP, polarization_condition⟩ := hiso

  have hn'S : IsUnit ((n : ℕ) : S) := by simpa using hn'.map φB
  have hid : eI.hom = 𝟙 X.A :=
    AlgebraicGeometry.PolarisedAbelianScheme.iso_hom_eq_id_of_three_le hn hn'S X.toPolarisedAbelianScheme eI he hmul hP polarization_condition
  rw [hid, Category.id_comp] at hproj

  have hΓ : Function.Bijective fun r : S => X.f.appTop ((Scheme.ΓSpecIso (.of S)).inv r) := by
    have h := GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_specIso_inv_comp_appTop_of_isPullback X.bundle
      (RingHom.id S) X.f (𝟙 X.A) (by
        rw [CommRingCat.ofHom_id, Spec.map_id]
        exact IsPullback.of_id_fst)
    exact h

  obtain ⟨c, hc⟩ := Scheme.Modules.ProjPresentation.exists_unit_appTop_smul_eq_of_toProj_eq_of_bijective X.frame P' hproj hΓ
  have hb : X.f.appLE ⊤ ⊤ le_top = X.f.appTop := Scheme.Hom.appLE_eq_app X.f

  set M : Matrix (Fin (N + 1)) (Fin (N + 1)) S :=
    (Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map φB with hMdef
  have hM : M = ((c : S) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S)) := by
    funext i
    apply X.frame_basis.1

    show (∑ j, ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (M i j))) • X.frame.σ j) =
      ∑ j, ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (((c : S) • (1 : Matrix _ _ S)) i j))) • X.frame.σ j
    rw [← hσ' i, hc i]
    have h1 : ∀ j, ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
        (((c : S) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S)) i j))) • X.frame.σ j =
        if i = j then (X.f.appTop ((Scheme.ΓSpecIso (.of S)).inv (c : S))) • X.frame.σ j else 0 := by
      intro j
      rw [Matrix.smul_apply, Matrix.one_apply]
      split_ifs
      · rw [smul_eq_mul, mul_one, hb]
      · rw [smul_zero, map_zero, map_zero, zero_smul]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_eq]
    simp

  have hI : (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1).map φB = (c : S) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) S) := by
    have ht := congrArg Matrix.transpose hM
    rw [hMdef, Matrix.transpose_map, Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one] at ht
    exact ht

  have hint' := ThetaLevel.isIntertwiner_inter δ (N + 1) B ω e ((γ)⁻¹).1 (hint γ⁻¹)
  have hcomm : ∀ z : ThetaLevel.Heis δ (N + 1),
      ThetaLevel.schrodMat δ (N + 1) S (φB ω) e (((γ)⁻¹).1 z) = ThetaLevel.schrodMat δ (N + 1) S (φB ω) e z := by
    intro z
    have h := congrArg (fun A : Matrix (Fin (N + 1)) (Fin (N + 1)) B => A.map φB) (hint'.2 z)
    simp only [Matrix.map_mul, ReframeActionFree.schrodMat_map, hI, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at h

    have h' := congrArg (fun A : Matrix (Fin (N + 1)) (Fin (N + 1)) S => ((c⁻¹ : Sˣ) : S) • A) h
    simp only [smul_smul, Units.inv_mul, one_smul] at h'
    exact h'.symm

  have hζS : (φB ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζuS : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (φB ζ) ^ j) := by
    intro j hj hj'
    simpa using (hζu j hj hj').map φB
  have hωS : (φB ω) ^ 2 = φB ζ := by rw [← map_pow, hω]
  have hγ := AlgebraicGeometry.ThetaLevel.eq_one_of_mem_gam_of_forall_schrodMat_apply_eq δ (N + 1) hδd S (φB ζ) (φB ω)
    hζS hζuS hωS e ((γ)⁻¹).1 ((γ)⁻¹).2 hcomm
  have : γ⁻¹ = 1 := Subtype.ext hγ
  exact inv_eq_one.mp this
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_eq_one_of_isReframe_inter_of_iso
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.eq_one_of_isChangeOfFrame_inter_of_iso
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : B))
    (hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] [Nontrivial S] (φB : B →+* S) (γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
    (X X' : FramedPolarisedAbelianScheme g N n S) (hX : X.IsThetaAdapted δ e)
    (hre : X.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map φB) X') (hiso : FramedPolarisedAbelianScheme.Iso X' X) :
    γ = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_eq_one_of_isReframe_inter_of_iso.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ)
      (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) → Γ →
        FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S),
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e → (act S s γ X).IsThetaAdapted δ e) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso (act S s 1 X) X) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ γ' : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso (act S s (γ * γ') X) (act S s γ (act S s γ' X))) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X X' : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso X X' → FramedPolarisedAbelianScheme.Iso (act S s γ X) (act S s γ X')) ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
          (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
          Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
          ∀ (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
          FramedPolarisedAbelianScheme.IsPullback φ X X' → FramedPolarisedAbelianScheme.IsPullback φ (act S s γ X) (act S' s' γ X')) ∧
      (∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X X' : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e → X'.IsThetaAdapted δ e →
          PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
          ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
            (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
            FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
            FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
            ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
              (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y') := by
  classical

  have hunitB : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), IsUnit (Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)) := by
    intro γ
    rw [Matrix.isUnit_transpose]
    exact (ThetaLevel.isIntertwiner_inter δ (N + 1) B ω e ((γ)⁻¹).1
      (AlgebraicGeometry.ThetaLevel.exists_isIntertwiner_of_mem_gam δ (N + 1) hδd B hd ζ ω hζ hζu hω e (γ⁻¹).1 (γ⁻¹).2)).1
  have hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U :=
    fun γ => AlgebraicGeometry.ThetaLevel.exists_isIntertwiner_of_mem_gam δ (N + 1) hδd B hd ζ ω hζ hζu hω e γ.1 γ.2

  have hpre : ∀ {S S' : Type} [CommRing S] [CommRing S'] (ψ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      (Spec.preimage (Spec.map (CommRingCat.ofHom ψ) ≫ s)).hom = ψ.comp (Spec.preimage s).hom := by
    intro S S' _ _ ψ s
    have h1 : Spec.preimage (Spec.map (CommRingCat.ofHom ψ) ≫ s) = Spec.preimage s ≫ CommRingCat.ofHom ψ := by
      apply Spec.map_injective
      rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
    rw [h1, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  let M : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) → (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)) →
      Matrix (Fin (N + 1)) (Fin (N + 1)) S :=
    fun S _ s γ => (Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map (Spec.preimage s).hom
  have hMunit : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1))),
      IsUnit (M S s γ) := by
    intro S _ s γ
    exact (hunitB γ).map (Spec.preimage s).hom.mapMatrix
  have hMcomp : ∀ {S S' : Type} [CommRing S] [CommRing S'] (ψ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1))),
      (M S s γ).map ψ = M S' (Spec.map (CommRingCat.ofHom ψ) ≫ s) γ := by
    intro S S' _ _ ψ s γ
    simp only [M, hpre, Matrix.map_map, RingHom.coe_comp]
  let act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) → (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)) →
      FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S :=
    fun S _ s γ X => (AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame X (M S s γ) (hMunit S s γ)).choose
  have hact : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
      (X : FramedPolarisedAbelianScheme g N n S), X.IsChangeOfFrame (M S s γ) (act S s γ X) :=
    fun S _ s γ X => (AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame X (M S s γ) (hMunit S s γ)).choose_spec
  refine ⟨(ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), inferInstance, inferInstance, act, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ s γ X
    obtain ⟨P', h₁, h₂, hX', -⟩ := hact S s γ X
    rw [hX']
  · intro S _ s γ X hX
    exact AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_isChangeOfFrame_inter g N n δ hδd e B hd ζ hζ hζu ω hω
      (Spec.preimage s).hom γ X (act S s γ X) (hact S s γ X) hX
  · intro S _ s X
    exact AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_isChangeOfFrame_inter_one g N n δ hδd e B hd ζ hζ hζu ω hω
      (Spec.preimage s).hom X (act S s 1 X) (hact S s 1 X)
  · intro S _ s γ γ' X
    exact AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_isChangeOfFrame_inter_mul g N n δ hδd e B hd ζ hζ hζu ω hω
      (Spec.preimage s).hom γ γ' X (act S s (γ * γ') X) (act S s γ' X) (act S s γ (act S s γ' X))
      (hact S s (γ * γ') X) (hact S s γ' X) (hact S s γ (act S s γ' X))
  · intro S _ s γ X X' h
    exact AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_iso_of_isChangeOfFrame (M S s γ) X X' (act S s γ X) (act S s γ X')
      h (hact S s γ X) (hact S s γ X')
  · intro S S' _ _ φ s s' hs γ X X' h
    have hre' : X'.IsChangeOfFrame ((M S s γ).map φ) (act S' s' γ X') := by
      rw [hMcomp φ s γ, hs]
      exact hact S' s' γ X'
    exact AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_of_isPullback_of_isChangeOfFrame φ (M S s γ) X (act S s γ X)
      X' (act S' s' γ X') h (hact S s γ X) hre'
  · intro S _ _ s γ X hX hiso
    exact AlgebraicGeometry.FramedPolarisedAbelianScheme.eq_one_of_isChangeOfFrame_inter_of_iso g N n δ hδd e B hd ζ hζ hζu ω hω
      hn hn' hint (Spec.preimage s).hom γ X (act S s γ X) hX (hact S s γ X) hiso
  · intro S _ s X X' hX hX' hiso
    obtain ⟨m, r, hr, hloc⟩ :=
      AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_cover_isChangeOfFrame_inter_iso_of_isThetaAdapted_of_iso g N n δ hδd e B hd
        ζ hζ hζu ω hω hn hn' hint (Spec.preimage s).hom X X' hX hX' hiso
    refine ⟨m, r, hr, fun j Y Y' hY hY' => ?_⟩
    obtain ⟨γ, hγ⟩ := hloc j Y Y' hY hY'
    refine ⟨γ, hγ _ ?_⟩
    have := hact (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y
    rw [← hMcomp] at this
    exact this
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ)
      (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) → Γ →
        FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S),
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e → (act S s γ X).IsThetaAdapted δ e) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso (act S s 1 X) X) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ γ' : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso (act S s (γ * γ') X) (act S s γ (act S s γ' X))) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X X' : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso X X' → FramedPolarisedAbelianScheme.Iso (act S s γ X) (act S s γ X')) ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
          (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
          Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
          ∀ (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
          FramedPolarisedAbelianScheme.IsPullback φ X X' → FramedPolarisedAbelianScheme.IsPullback φ (act S s γ X) (act S' s' γ X')) ∧
      (∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (γ : Γ)
          (X : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X X' : FramedPolarisedAbelianScheme g N n S),
          X.IsThetaAdapted δ e → X'.IsThetaAdapted δ e →
          PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
          ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
            (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
            FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
            FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
            ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
              (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_quasiProjective_of_sq_eq


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH)) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of B))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πM) := by
  classical

  have hcard : Fintype.card (Fin (N + 1)) = Fintype.card ((i : Fin g) → ZMod (δ i)) := by
    rw [Fintype.card_fin, Fintype.card_pi]; simp only [ZMod.card]; exact hδd.symm
  obtain ⟨e⟩ : Nonempty (Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) := ⟨Fintype.equivOfCardEq hcard⟩
  exact AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_thetaCore
    g N n δ hδd e hn B hn' hd ζ hζ hζu H πH ptH hH hsep hqc hfp hAF hQP
    (AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isClosedImmersion_iff_isThetaAdapted
      g N n δ hδd e hn B hn' hd ζ hζ hζu H πH ptH hH hsep hqc hfp hAF hQP)
    (AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq
      g N n δ hδd e hn B hn' hd ζ hζ hζu ω hω)
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_quasiProjective_of_sq_eq
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_quasiProjective_of_sq_eq
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH)) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of B))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πM) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_quasiProjective_of_sq_eq.solution
end
