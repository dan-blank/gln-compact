import ForMathlib.NumberTheory.HeckeCharacter.Defs
import ForMathlib.NumberTheory.NumberField.InfinitePlaces

noncomputable section
namespace HeckeCharacter
open NumberField Complex AlgebraicNumberTheory
open scoped Classical ComplexConjugate

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

structure InfinityType (K : Type) [Field K] where
  k : InfinitePlace K → ℤ
  t : InfinitePlace K → ℝ

def InfinityType.IsNormalized (T : InfinityType K) : Prop := ∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w = 0

def InfinityType.neg (T : InfinityType K) : InfinityType K := ⟨-T.k, -T.t⟩

def InfinityType.eval (T : InfinityType K) (a : K) : ℂ :=
  ∏ w : InfinitePlace K, (w.embedding a / (w a : ℝ)) ^ T.k w * cexp (I * w.mult * T.t w * Real.log (w a))

example : (⟨fun _ => 1, 0⟩ : InfinityType ℚ).eval (-2) = -1 := by
  rw [InfinityType.eval, Fintype.prod_subsingleton _ Rat.infinitePlace, ← InfinitePlace.norm_embedding_eq]
  simp

def InfinityType.degree (T : InfinityType K) (w : InfinitePlace K) : ℕ :=
  if w.IsReal then (T.k w).natAbs % 2 else (T.k w).natAbs

def InfinityType.gammaFactor (T : InfinityType K) (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K, if w.IsReal then Gammaℝ (s - I * T.t w + T.degree w)
    else Gammaℂ (s - I * T.t w + T.degree w / 2)

theorem InfinityType.eval_mul (T : InfinityType K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : T.eval (a * b) = T.eval a * T.eval b := by
  rw [InfinityType.eval, InfinityType.eval, InfinityType.eval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_mul, map_mul, Real.log_mul ((map_ne_zero w).2 ha) ((map_ne_zero w).2 hb), ofReal_mul, ofReal_add, mul_add,
    Complex.exp_add, mul_div_mul_comm, mul_zpow]
  ring

theorem InfinityType.norm_eval (T : InfinityType K) (a : K) (ha : a ≠ 0) : ‖T.eval a‖ = 1 := by
  rw [InfinityType.eval, norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [norm_mul, norm_zpow, norm_embedding_div_eq_one w ha, one_zpow, one_mul, Complex.norm_exp]
  simp

theorem InfinityType.eval_ne_zero (T : InfinityType K) {x : K} (hx : x ≠ 0) : T.eval x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [T.norm_eval x hx]; exact one_ne_zero)

theorem InfinityType.isMulOffZero_eval (T : InfinityType K) : IsMulOffZero T.eval :=
  ⟨T.eval_mul, fun _ => T.eval_ne_zero⟩

theorem InfinityType.eval_neg (T : InfinityType K) (a : K) : T.neg.eval a = conj (T.eval a) := by
  rw [InfinityType.eval, InfinityType.eval, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hu : (w.embedding a / (w a : ℝ))⁻¹ = conj (w.embedding a / (w a : ℝ)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact Complex.inv_eq_conj (norm_embedding_div_eq_one w ha)
  rw [map_mul, map_zpow₀, ← hu, inv_zpow, ← zpow_neg, ← Complex.exp_conj]
  simp [InfinityType.neg]

theorem InfinityType.eval_div (T : InfinityType K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : T.eval (a / b) = T.eval a / T.eval b := by
  have h := InfinityType.eval_mul T (a / b) b (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  rw [h, mul_div_cancel_right₀ _ (T.eval_ne_zero hb)]

theorem InfinityType.eval_eq_exp_of_degree_eq_zero (T : InfinityType K) (hk : ∀ w, T.degree w = 0) (a : K) (ha : a ≠ 0) :
    T.eval a = cexp (I * (∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w * Real.log (w a) : ℝ)) := by
  rw [ofReal_sum, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw := hk w
  unfold InfinityType.degree at hw
  have h1 : (w.embedding a / ((w a : ℝ) : ℂ)) ^ T.k w = 1 := by
    split_ifs at hw with hr
    · obtain ⟨j, hj⟩ : Even (T.k w) := Int.natAbs_even.1 (Nat.even_iff.2 hw)
      have hr' := InfinitePlace.embedding_of_isReal_apply hr a
      rw [← InfinitePlace.norm_embedding_eq, ← hr', Complex.norm_real, Real.norm_eq_abs, ← ofReal_div, hj,
        ← two_mul, zpow_mul, zpow_two, ← ofReal_mul, div_mul_div_comm, abs_mul_abs_self, div_self,
        ofReal_one, one_zpow]
      have : InfinitePlace.embedding_of_isReal hr a ≠ 0 := by simpa using ha
      exact mul_ne_zero this this
    · rw [Int.natAbs_eq_zero.1 hw, zpow_zero]
  rw [h1, one_mul]
  congr 1
  push_cast
  ring

theorem InfinityType.eval_eq_one_of_t_and_degree_eq_zero (T : InfinityType K) (ht : T.t = 0) (hk : ∀ w, T.degree w = 0) (a : K) (ha : a ≠ 0) :
    T.eval a = 1 := by
  simp [InfinityType.eval_eq_exp_of_degree_eq_zero T hk a ha, ht]

lemma InfinityType.IsNormalized.neg {T : InfinityType K} (hT : T.IsNormalized) : T.neg.IsNormalized := by
  unfold InfinityType.IsNormalized at *
  simpa [InfinityType.neg, Finset.sum_neg_distrib] using hT

theorem InfinityType.conj_eval_div (T : InfinityType K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    conj (T.eval (a / b)) = T.eval b / T.eval a := by
  rw [← Complex.inv_eq_conj (T.norm_eval _ (div_ne_zero ha hb)), T.eval_div a b ha hb, inv_div]

def InfinityType.pow (T : InfinityType K) (j : ℕ) : InfinityType K := ⟨fun w => T.k w * j, fun w => T.t w * j⟩

def InfinityType.shift (T : InfinityType K) (t : ℝ) : InfinityType K := ⟨T.k, fun w => T.t w - t⟩

end HeckeCharacter
