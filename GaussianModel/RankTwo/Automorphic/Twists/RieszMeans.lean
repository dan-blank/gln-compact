import GaussianModel.RankTwo.Automorphic.Twists.MellinIntegrals
import GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic.Twists
open Complex Set MeasureTheory GaussianFoundations.HeckeCharacters₂ NumberField
open scoped Real ContDiff
variable {f g L : ℂ → ℂ} {a b σ B : ℝ}

theorem bump_eq_zero {x : ℝ} (h : 1 ≤ |x|) : bump x = 0 := expNegInvGlue.zero_of_nonpos (by simpa)

theorem bump_smooth : ContDiff ℝ ∞ fun x => (bump x : ℂ) := ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (by fun_prop))

theorem bump_compact : HasCompactSupport fun x => (bump x : ℂ) := .intro (isCompact_closedBall 0 1) fun x h => by
  rw [bump_eq_zero (le_of_lt (by simpa using h)), ofReal_zero]

def smear (f : ℂ → ℂ) : ℝ → ℝ → ℂ := vert fun s => f s * lap (bump ·) s

theorem Slow.thin (h : Slow f a b) (l : -1 ≤ a) (u : b ≤ 1) : Thin (fun s => f s * lap (bump ·) s) a b := by
  obtain ⟨d, M, _, k, h⟩ := h
  obtain ⟨C, _, e⟩ := lap_le bump_smooth bump_compact (k + 2)
  refine ⟨d.mul (differentiable_lap (fast bump_smooth.continuous bump_compact)).differentiableOn, M * C, 0, fun s m _ => ?_⟩
  grw [norm_mul, h s m, e s (abs_le.2 (Icc_subset_Icc l u m)), Real.rpow_le_rpow_of_exponent_le (z := 2) (by simp) (by norm_num), Real.rpow_two, pow_add]
  field_simp; rfl

theorem Slow.shift (h : Slow f a b) (l : -1 ≤ a) (le : a ≤ b) (u : b ≤ 1) (y) : smear f a y = smear f b y := (h.thin l u).shift le y

theorem hasSum_smear {ι} [Countable ι] {c : ι → ℂ} {x : ι → ℝ} (l : -1 ≤ σ) (u : σ ≤ 1) (h : ∀ w : ℂ, w.re = σ → HasSum (fun n => c n * exp (-w * x n)) (f w)) (y) :
    HasSum (fun n => c n * bump (y - x n)) (smear f σ y) := by
  have i := (Slow.thin (f := fun _ => 1) ⟨by fun_prop, 1, by simp, 0, by simp⟩ l u).integrable (σ := σ) (by simp)
  simp only [one_mul] at i
  refine (hasSum_line h i y).congr_fun fun n => ?_
  rw [vert_lap bump_smooth.continuous ((fast bump_smooth.continuous bump_compact).exp_mul' σ).integrable i, bump, bump, neg_sq]

theorem smear_sq_le (A : ℕ) : ∃ C ≥ 0, ∀ (f : ℂ → ℂ) (σ y : ℝ) (p : ℝ → ℝ), |σ| ≤ 1 → Integrable (fun t => p t ^ 2 * (1 + t ^ 2)⁻¹) →
    (∀ t : ℝ, rexp (σ * y) * ‖f (σ + t * I)‖ ≤ p t * (1 + |t|) ^ A) → ‖smear f σ y‖ ^ 2 ≤ C * ∫ t, p t ^ 2 * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C, _, e⟩ := lap_le bump_smooth bump_compact (A + 2)
  refine ⟨4 * C ^ 2, by positivity, fun f σ y p m i h => ?_⟩
  set X := ‖∫ t : ℝ, exp ((σ + t * I) * y) * (f (σ + t * I) * lap (bump ·) (σ + t * I))‖
  have x : ‖smear f σ y‖ ≤ X := (norm_div ..).trans_le (div_le_self (norm_nonneg _) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi]))
  have j := integrable_inv_one_add_sq.const_mul (X ^ 2 / 8)
  have := norm_integral_le_of_norm_le (f := fun t : ℝ => X • (exp ((σ + t * I) * y) * (f (σ + t * I) * lap (bump ·) (σ + t * I))))
    (j.add (i.const_mul (2 * C ^ 2))) (.of_forall fun t => ?_)
  · rw [integral_add' j (i.const_mul _), integral_smul, norm_smul, norm_norm, integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at this
    grw [x]; nlinarith [Real.pi_le_four, sq_nonneg X]
  have : 0 ≤ p t := nonneg_of_mul_nonneg_left ((h t).trans' (by positivity)) (by positivity)
  calc _ = X * (rexp (σ * y) * ‖f (σ + t * I)‖ * ‖lap (bump ·) (σ + t * I)‖) := by simp [norm_exp, X, mul_assoc]
    _ ≤ X * C * p t * ((1 + |t|) ^ 2)⁻¹ := by grw [h, e _ (by simpa)]; simp [pow_add]; field_simp; rfl
    _ ≤ (X ^ 2 / 8 + 2 * C ^ 2 * p t ^ 2) * (1 + t ^ 2)⁻¹ := by gcongr <;> nlinarith [sq_nonneg (X - 4 * C * p t), sq_abs t, abs_nonneg t]
    _ = _ := by simp; ring

variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)}

instance instCountableIdealRingOfIntegers : Countable (Ideal (𝓞 F)) := have : Countable (𝓞 F) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  Function.Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span s) IsNoetherian.noetherian

theorem div_cpow (h : 𝔫 ≠ ⊥) (z s : ℂ) : z / (𝔫.absNorm : ℂ) ^ s = z * exp (-s * Real.log 𝔫.absNorm) := by
  rw [cpow_def_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff]), natCast_log, neg_mul, exp_neg, mul_comm s, div_eq_mul_inv]

def Sums (b : Ideal (𝓞 F) → ℂ) (L : ℂ → ℂ) : Prop := ∀ s : ℂ, 1 < s.re → HasSum (fun 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s) (L s)

theorem Sums.add {b : Ideal (𝓞 F) → ℂ} (h : Sums b L) {s w : ℂ} (p : 0 < s.re) (l : 1 < (s + w).re) :
    HasSum (fun 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s * exp (-w * Real.log 𝔫.absNorm)) (L (s + w)) := (h _ l).congr_fun fun 𝔫 => by
  by_cases z : 𝔫 = ⊥
  · simp [z, ne_zero_of_re_pos p, ne_zero_of_one_lt_re l]
  rw [div_cpow z, div_cpow z, mul_assoc, ← exp_add]; ring_nf

end Automorphic.Twists
