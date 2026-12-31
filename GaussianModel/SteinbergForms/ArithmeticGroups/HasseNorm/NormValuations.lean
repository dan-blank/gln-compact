import GaussianModel.Foundations.ArtinReciprocity.FrobeniusArtinMap
import GaussianModel.Foundations.Ideles.FiniteCompletions
import Mathlib.NumberTheory.RamificationInertia.Galois

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal Filter
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : Place F} {a b : F}

def ord (v : Place F) (a : F) : ℤ := -(v.valuation F a).log

@[simp] theorem ord_zero : ord v 0 = 0 := by simp [ord]
@[simp] theorem ord_one : ord v 1 = 0 := by simp [ord]
@[simp] theorem ord_neg : ord v (-a) = ord v a := by simp [ord]
@[simp] theorem ord_inv : ord v a⁻¹ = -ord v a := by simp [ord]
@[simp] theorem ord_pow (k : ℕ) : ord v (a ^ k) = k * ord v a := by simp [ord]
@[simp] theorem ord_zpow (k : ℤ) : ord v (a ^ k) = k * ord v a := by simp [ord]
theorem ord_mul (h : a ≠ 0) (k : b ≠ 0) : ord v (a * b) = ord v a + ord v b := by simp [ord, WithZero.log_mul, h, k, add_comm]
theorem valuation_eq (h : a ≠ 0) : v.valuation F a = WithZero.exp (-ord v a) := by simp [ord, h]

theorem norm_eq (h : a ≠ 0) : ‖algebraMap F (v.adicCompletion F) a‖ = (pnorm v : ℝ) ^ (-ord v a) :=
  norm_eq_zpow ((valued_algebraMap v a).trans (valuation_eq h))

theorem norm_eq_iff (h : a ≠ 0) (k : ℤ) : ‖algebraMap F (v.adicCompletion F) a‖ = (pnorm v : ℝ) ^ k ↔ ord v a = -k := by
  rw [norm_eq h, zpow_right_inj₀ (pnorm_pos v) (one_lt_pnorm' v).ne']; omega

theorem ord_eq_of_lt (h : ‖algebraMap F (v.adicCompletion F) a - algebraMap F _ b‖ < ‖algebraMap F (v.adicCompletion F) b‖) : ord v a = ord v b := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rw [sub_add_cancel, max_eq_right h.le] at e
  have p := (norm_nonneg _).trans_lt h
  have z : a ≠ 0 := (map_ne_zero _).1 (norm_pos_iff.1 (e ▸ p))
  rwa [norm_eq ((map_ne_zero _).1 (norm_pos_iff.1 p)), norm_eq_iff z, neg_neg] at e

theorem ord_int {a : 𝓞 F} (h : a ≠ 0) : ord v a = multiplicity v.asIdeal (span {a}) := by
  rw [ord, RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity h]; simp

@[simp] theorem ord_uniformiser : ord v (uniformiser v) = 1 := by
  rw [ord, RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap, intValuation_uniformiser]; simp

theorem mult_mul {I J : Ideal (𝓞 F)} (i : I ≠ ⊥) (j : J ≠ ⊥) : multiplicity v.asIdeal (I * J) = multiplicity v.asIdeal I + multiplicity v.asIdeal J :=
  multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero i j))

theorem mult_ne {w : Place F} (h : v ≠ w) (k : ℕ) : multiplicity v.asIdeal (w.asIdeal ^ k) = 0 := multiplicity_eq_zero_of_not_dvd fun d =>
  h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (le_of_dvd (v.prime.dvd_of_dvd_pow d))).symm)

theorem norm_nat_lt {N : ℕ} : ‖(N : v.adicCompletion F)‖ < 1 ↔ (N : 𝓞 F) ∈ v.asIdeal := by
  rw [← norm_int_lt_iff, RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast]

variable (F) in
theorem finite_over {N : ℕ} (h : N ≠ 0) : {v : Place F | (N : 𝓞 F) ∈ v.asIdeal}.Finite :=
  (eventually_cofinite.1 (eventually_norm_nat F h)).subset fun _ m => (norm_nat_lt.2 m).ne

scoped instance instMulActionAlgEquivRatPlace : MulAction Gal(F/ℚ) (Place F) where
  smul τ v := ⟨τ • v.asIdeal, inferInstance, (smul_ne_zero_iff_ne τ).2 v.ne_bot⟩
  one_smul v := HeightOneSpectrum.ext (one_smul _ v.asIdeal)
  mul_smul _ _ v := HeightOneSpectrum.ext (mul_smul _ _ v.asIdeal)

theorem asIdeal_smul (τ : Gal(F/ℚ)) : (τ • v).asIdeal = τ • v.asIdeal := rfl

@[simp] theorem nat_mem_smul {τ : Gal(F/ℚ)} {N : ℕ} : (N : 𝓞 F) ∈ (τ • v).asIdeal ↔ (N : 𝓞 F) ∈ v.asIdeal := by
  rw [asIdeal_smul, mem_pointwise_smul_iff_inv_smul_mem, ← MulSemiringAction.toRingHom_apply, map_natCast]

variable (K) in
def deg (v : Place F) : ℕ := v.asIdeal.inertiaDegIn (𝓞 K)

variable (K) in
def Unramified (v : Place F) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver v.asIdeal → ∀ g : Gal(K/F), (∀ x, g • x - x ∈ P) → g = 1

theorem coe_intNorm (x : 𝓞 K) : (Algebra.intNorm (𝓞 F) (𝓞 K) x : F) = Algebra.norm F (x : K) := Algebra.algebraMap_intNorm (L := K) x

variable [IsGalois F K]

theorem deg_eq (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver v.asIdeal] : deg K v = P.inertiaDeg (𝓞 F) := inertiaDegIn_eq_inertiaDeg _ P Gal(K/F)

theorem relNorm_eq (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver v.asIdeal] : relNorm (𝓞 F) P = v.asIdeal ^ deg K v := by
  rw [deg_eq P, relNorm_eq_pow_of_isMaximal P v.asIdeal]

variable (v) in
theorem mult_relNorm {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : deg K v ∣ multiplicity v.asIdeal (relNorm (𝓞 F) I) ∧
    (IsCoprime (v.asIdeal.map (algebraMap _ _)) I → multiplicity v.asIdeal (relNorm (𝓞 F) I) = 0) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ I u => simp [multiplicity_of_isUnit_right (u.map (relNorm (𝓞 F)))]
  | h₃ I P z p ih =>
    have m := (isPrime_of_prime p).isMaximal p.ne_zero
    obtain ⟨w, o⟩ : ∃ w : Place F, P.LiesOver w.asIdeal := ⟨⟨P.under _, inferInstance, NeZero.ne _⟩, ⟨rfl⟩⟩
    rw [map_mul, mult_mul (mt relNorm_eq_bot_iff.1 p.ne_zero) (mt relNorm_eq_bot_iff.1 z), relNorm_eq (v := w) P]
    obtain rfl | n := eq_or_ne v w
    · rw [multiplicity_pow_self_of_prime v.prime]
      exact ⟨dvd_add dvd_rfl (ih z).1, fun c => (m.ne_top ((sup_eq_right.2 (map_le_of_le_comap o.1.le)).symm.trans c.of_mul_right_left.sup_eq)).elim⟩
    · rw [mult_ne n, zero_add]; exact ⟨(ih z).1, fun c => (ih z).2 c.of_mul_right_right⟩

theorem ord_norm {x : 𝓞 K} (h : x ≠ 0) : ord v (Algebra.norm F (x : K)) = multiplicity v.asIdeal (relNorm (𝓞 F) (span {x})) := by
  rw [relNorm_singleton, ← coe_intNorm, ord_int (by simpa)]

variable (v) in
theorem deg_dvd (x : K) : (deg K v : ℤ) ∣ ord v (Algebra.norm F x) := by
  obtain ⟨x, y, m, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  obtain rfl | z := eq_or_ne x 0
  · simp
  have y0 := nonZeroDivisors.ne_zero m
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, ord_mul (by simpa) (by simpa), ord_inv, ord_norm z, ord_norm y0]
  exact dvd_sub (mult_relNorm v (by simpa)).1.natCast (mult_relNorm v (by simpa)).1.natCast

theorem exists_relNorm {t : 𝓞 F} (z : t ≠ 0) (h : ∀ v : Place F, (deg K v : ℤ) ∣ ord v t) : ∃ I : Ideal (𝓞 K), relNorm (𝓞 F) I = span {t} := by
  rw [← finprod_heightOneSpectrum_pow_multiplicity (I := span {t}) (by simpa)]
  refine finprod_induction (fun J => ∃ I : Ideal (𝓞 K), relNorm (𝓞 F) I = J) ⟨1, map_one _⟩ (fun _ _ ⟨I, i⟩ ⟨J, j⟩ => ⟨I * J, by rw [map_mul, i, j]⟩) fun v => ?_
  obtain ⟨P, _, _⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
  obtain ⟨k, e⟩ := Int.natCast_dvd_natCast.1 (ord_int (v := v) z ▸ h v)
  exact ⟨P ^ k, by rw [map_pow, relNorm_eq (v := v) P, e, pow_mul]⟩

end SteinbergForms.Hasse
