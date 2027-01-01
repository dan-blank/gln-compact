import GaussianModel.MaassForms.HardSubspace.Permutations.OrderGrading
import GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations Finset MeasureTheory
variable {K K' : Lin} [Tensor K] [Tensor K'] {α ν κ : Type*} [Fintype α] [Fintype ν] [Fintype κ] (Q : Partition K α) (y : ν → α → ℝ)

def charge (x : ν → ℝ) (a : α) : ℝ := (y · a) ⬝ᵥ x

def tilt (X : K.Sub Unit) (k : ν) : ℝ := ∑ a, y k a * ∫ x, x k * grade Q (charge y x) X a ∂gauss ν

theorem charge_add (x v : ν → ℝ) (t : ℝ) (a) : charge y (x + t • v) a = charge y x a + t * charge y v a := by simp [charge]

@[fun_prop] theorem measurable_graded (X a) : Measurable fun x => grade Q (charge y x) X a :=
  (measurable_grade Q X a).comp (by unfold charge; fun_prop)

theorem abs_grade_le {c X a} : |grade Q c X a| ≤ rk (Q a) := (abs_of_nonneg (grade_nonneg Q)).trans_le (grade_le Q)

theorem integrable_graded (X k a) : Integrable (fun x => x k * grade Q (charge y x) X a) (gauss ν) :=
  integrable_eval_mul k (by fun_prop) fun _ => abs_grade_le Q

theorem tilt_eq (X k) : tilt Q y X k = ∫ x, x k * ∑ a, y k a * grade Q (charge y x) X a ∂gauss ν := by
  simp only [tilt, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrable_graded Q y X k a).const_mul _]; simp only [mul_sum, mul_left_comm]

theorem abs_grade_sub_le {c X Y a} : |grade Q c X a - grade Q c Y a| ≤ rk (Q a) :=
  abs_sub_le_of_nonneg_of_le (grade_nonneg Q) (grade_le Q) (grade_nonneg Q) (grade_le Q)

theorem exists_weights [DecidableEq α] (X) {z : α → ν} (h : ∀ b a, y (z b) a = if a = b then 1 else 0) :
    ∃ μ : α → α → ℝ, (∀ a b, a ≠ b → 0 ≤ μ a b) ∧ ∀ k, 2 * tilt Q y X k = ∑ a, ∑ b, μ a b * (y k a - y k b) ^ 2 := by
  classical
  let V a k := ∫ x, x k * grade Q (charge y x) X a ∂gauss ν
  have le a v (l : ∀ b, charge y v a ≤ charge y v b) : v ⬝ᵥ V a ≤ 0 := by
    rw [dotProduct, ← integral_dot_mul v (by fun_prop) fun _ => abs_grade_le Q]
    exact integral_dot_mul_nonpos fun x t p => grade_le_grade Q fun b => by simp only [charge_add]; nlinarith [l b]
  have eq a v t (e : ∀ b, charge y v b = t) : v ⬝ᵥ V a = 0 :=
    (le a v (by simp [e])).antisymm (by simpa using le a (-v) (by simp_all [charge]))
  have row a : ∑ b, V a (z b) = 0 := by
    simpa [sum_dotProduct] using eq a (∑ b, Pi.single (z b) 1) 1 (by simp [charge, dotProduct_sum, h])
  have col k : ∑ a, V a k = 0 := by
    rw [← integral_finsetSum _ fun a _ => integrable_graded ..]; simp [← mul_sum, sum_grade, integral_mul_const, integral_eval_gauss]
  have e a k : V a k = ∑ b, y k b * V a (z b) := by
    have := eq a (Pi.single k 1 - ∑ b, y k b • Pi.single (z b) 1) 0 (by simp [charge, dotProduct_sum, h])
    rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at this; simpa using this
  refine ⟨fun a b => -V a (z b), fun a b n => ?_, fun k => ?_⟩
  · simpa using le a (Pi.single (z b) 1) fun d => by simp only [charge, dotProduct_single, h, n, ite_false, zero_mul]; positivity
  have r a b : -V a (z b) * (y k a - y k b) ^ 2 = 2 * (y k a * (y k b * V a (z b))) - y k a ^ 2 * V a (z b) - y k b ^ 2 * V a (z b) := by ring
  simp only [r, sum_sub_distrib, ← mul_sum, row, ← e]; rw [sum_comm]; simp [← mul_sum, col]; rfl

theorem le_sum_tilt (X) {k} {f : α → Bool} {r : ℝ} (h : ∀ a, y k a = if f a then r else 0) :
    r * width (Q.map f) X * meanPos ≤ ∑ k, tilt Q y X k := by
  classical
  obtain ⟨c, c', w⟩ := exists_orders Q X f
  let φ a (x : ν → ℝ) := grade Q (if 0 < x k then c else c') X a
  have m a : Measurable (φ a) := (measurable_grade Q X a).comp (.ite (by measurability) measurable_const measurable_const)
  have s {φ : α → (ν → ℝ) → ℝ} (m : ∀ a, Measurable (φ a)) (b : ∀ a x, |φ a x| ≤ rk (Q a)) :
      ∑ k, ∑ a, y k a * ∫ x, x k * φ a x ∂gauss ν = ∫ x, ∑ a, charge y x a * φ a x ∂gauss ν ∧
        Integrable (fun x => ∑ a, charge y x a * φ a x) (gauss ν) := by
    have i a (_ : a ∈ univ) : Integrable (fun x => charge y x a * φ a x) (gauss ν) := integrable_dot_mul _ (m a) (b a)
    rw [sum_comm, integral_finsetSum _ i]
    exact ⟨sum_congr rfl fun a _ => (integral_dot_mul _ (m a) (b a)).symm, integrable_finsetSum _ i⟩
  have A := s m fun _ _ => abs_grade_le Q
  have B := s (measurable_graded Q y X) fun _ _ => abs_grade_le Q
  refine le_trans ?_ ((integral_mono A.2 B.2 fun x => sum_mul_grade_le ..).trans B.1.ge)
  have e a : ∫ x, x k * φ a x ∂gauss ν = meanPos * (grade Q c X a - grade Q c' X a) := by
    have := integral_sub (integrable_eval_mul k (m a) fun _ => abs_grade_le Q)
      (integrable_eval_mul k (measurable_const (a := grade Q c' X a)) fun _ => le_rfl)
    rw [integral_mul_const, integral_eval_gauss, zero_mul, sub_zero] at this
    rw [← this, ← integral_max_gauss k, ← integral_mul_const]; congr 1; ext x; simp only [φ]; grind
  rw [← A.1, sum_eq_single_of_mem k (mem_univ k)]
  · simp only [e, h, ite_mul, zero_mul, ← sum_filter, ← mul_sum, sum_sub_distrib, w]; linarith
  refine fun j _ n => sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  simpa using integral_dot_mul_eq_zero (v := Pi.single j 1) (φ := φ a) fun x t => by simp [φ, n.symm]

end Maass.HardSubspace₂.Permutations
