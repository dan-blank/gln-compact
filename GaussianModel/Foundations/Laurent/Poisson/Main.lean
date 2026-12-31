import GaussianModel.Foundations.Statement.Poisson
import GaussianModel.Foundations.Laurent.Poisson.Characters
import GaussianModel.Foundations.Laurent.Series.Ultrapower
import GaussianModel.Foundations.Laurent.Dirichlet.Semigroup
import GaussianModel.Foundations.CompactLieGroups.NearestOrbitPoint
import GaussianModel.Foundations.CompactLieGroups.RankOne.Main
import GaussianModel.Foundations.Laurent.Clifford.InvariantMetric
import GaussianModel.Foundations.Laurent.GaussLemma.Main
import GaussianModel.Foundations.Laurent.Residue.Unramified
import GaussianModel.Foundations.Laurent.ClassicalSeries.PowerSeries
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.RationalFunctions

noncomputable section
namespace GaussianFoundations.Laurent.Poisson
open MeasureTheory GaussianFoundations.Lie Dirichlet Polynomial Function Set
open scoped Quaternion
local notation "dg" => haarLaw S3

def height (g : S3) : ℝ := g.1.re

@[local fun_prop] theorem continuous_height : Continuous height := S3.re_cont continuous_id

attribute [local fun_prop] Quaternion.continuous_re

theorem by_parts (f : ℝ[X]) : ∫ g, ((1 - X ^ 2) * derivative f - 3 * X * f).eval (height g) ∂dg = 0 := by
  have key (u : S3) (z : u.1.re = 0) : ∫ g, f.derivative.eval (height g) * height (u * g) ^ 2 - f.eval (height g) * height g ∂dg = 0 := by
    have s := S3.sum_sq u
    let a (θ : ℝ) : S3 := ⟨θ.cos • 1 + θ.sin • u.1, S3.mem.2 (by simp [z] at s ⊢; linear_combination θ.sin ^ 2 * s + θ.cos_sq_add_sin_sq)⟩
    have x θ g : height (a θ * g) = θ.cos * height g + θ.sin * height (u * g) := by simp [height, a, z]; ring
    have y θ g : height (u * (a θ * g)) = θ.cos * height (u * g) - θ.sin * height g := by
      simp [height, a, z] at s ⊢; linear_combination -θ.sin * g.1.re * s
    set D := fun g => f.derivative.eval (height g) * height (u * g) ^ 2 - f.eval (height g) * height g
    have c : Continuous D := by fun_prop
    obtain ⟨M, b⟩ := (isCompact_range c.norm).bddAbove
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dg) (x₀ := 0) (bound := fun _ => M)
      (F := fun θ g => f.eval (height (a θ * g)) * height (u * (a θ * g))) (F' := fun θ g => D (a θ * g)) Filter.univ_mem
      (.of_forall fun _ => by fun_prop) integrable (by fun_prop) (.of_forall fun _ _ _ => b ⟨_, rfl⟩) integrable (.of_forall fun g θ _ => by
        simp only [D, x, y]
        exact (((f.hasDerivAt _).comp θ ((θ.hasDerivAt_cos.mul_const _).add (θ.hasDerivAt_sin.mul_const _))).mul
          ((θ.hasDerivAt_cos.mul_const _).sub (θ.hasDerivAt_sin.mul_const _))).congr_deriv (by simp; ring))).2
    simp only [integral_mul_left_eq_self D, integral_mul_left_eq_self fun g => f.eval (height g) * height (u * g)] at this
    exact this.unique (hasDerivAt_const ..)
  have := congr($(key S3.I rfl) + $(key S3.J rfl) + $(key (S3.I * S3.J) (by simp)))
  rw [← integral_add integrable integrable, ← integral_add integrable integrable, add_zero, add_zero] at this
  refine .trans (congrArg _ (funext fun g => ?_)) this
  simp [height]; linear_combination -f.derivative.eval g.1.re * S3.sum_sq g

def χ (n : ℕ) (g : S3) : ℝ := (Chebyshev.U ℝ (n - 1)).eval (height g)

@[local fun_prop] theorem continuous_χ (n) : Continuous (χ n) := by unfold χ; fun_prop
@[simp] theorem χ_zero (g) : χ 0 g = 0 := by simp [χ]
@[simp] theorem χ_one (g) : χ 1 g = 1 := by simp [χ]

theorem χ_rec (n g) : χ (n + 2) g = 2 * height g * χ (n + 1) g - χ n g := by
  rw [χ, show ((n + 2 : ℕ) - 1 : ℤ) = n + 1 by omega, Chebyshev.U_add_one]; simp [χ]

theorem integral_rec {f : S3 → ℝ} (c : Continuous f) (n) :
    ∫ g, χ (n + 2) g * f g ∂dg = ∫ g, χ (n + 1) g * (2 * height g * f g) ∂dg - ∫ g, χ n g * f g ∂dg := by
  rw [← integral_sub integrable integrable]; congr 1; ext g; rw [χ_rec]; ring

theorem orthonormal (m n) : ∫ g, χ m g * χ n g ∂dg = if m = n ∧ n ≠ 0 then 1 else 0 := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simp [eq_comm]
  | one =>
    obtain _ | _ | n := n; · simp
    · simp
    have := by_parts (derivative (Chebyshev.U ℝ (n + 1)))
    have e := Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℝ) (n + 1)
    simp only [iterate_succ_apply, iterate_zero_apply] at e; rw [e] at this
    simpa [χ, integral_neg, integral_const_mul, Nat.cast_add_one_ne_zero, show (n + 1 + 2 : ℝ) ≠ 0 by positivity] using this
  | more m a b =>
    obtain _ | n := n; · simp
    rw [integral_rec (continuous_χ _)]
    simp only [← fun g => eq_sub_iff_add_eq.1 (χ_rec n g), mul_add]
    rw [integral_add integrable integrable, a, b, b]; grind

theorem trace_eq (ρ : Irrep S3) (g) : (ρ.hom g).trace = χ ρ.dim g := by
  have cl {a b} (h : height a = height b) : (ρ.hom a).trace = (ρ.hom b).trace := by
    obtain ⟨g, rfl⟩ := S3.conj_of_re h; rw [map_mul, map_mul, Matrix.trace_mul_cycle]; simp [← map_mul]
  have inv g : (ρ.hom g⁻¹).trace = (ρ.hom g).trace := cl (by simp [height, S3.inv_eq])
  obtain ⟨f, c, e⟩ : ∃ f : S3 → ℝ, Continuous f ∧ ∀ g, (ρ.hom g).trace = f g := ⟨_, Complex.continuous_re.comp ρ.continuous.matrix_trace,
    fun g => (Complex.conj_eq_iff_re.1 ((Matrix.trace_conjTranspose _).symm.trans ((congrArg _ (ρ.star_eq g)).trans (inv g)))).symm⟩
  have one : ∫ g, f g * f g ∂dg = 1 := by have := mean_sq ρ; simp only [inv] at this; simp only [e, ← Complex.ofReal_mul, integral_complex_ofReal] at this; exact mod_cast this
  have sq {P : S3 → ℝ} (d : Continuous P) : ∫ g, (f g - P g) ^ 2 ∂dg = 1 + ∫ g, P g * P g ∂dg - 2 * ∫ g, P g * f g ∂dg := by
    rw [← one, ← integral_const_mul, ← integral_add integrable integrable, ← integral_sub integrable integrable]; congr 1; ext; ring
  have int n (k : ℕ) : ∃ a : ℤ, ∫ g, χ n g * ((2 * height g) ^ k * f g) ∂dg = a := by
    induction n using Nat.twoStepInduction generalizing k with
    | zero => exact ⟨0, by simp⟩
    | one =>
      obtain ⟨m, _, _, σ, c, t⟩ : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (σ : S3 →* Matrix m m ℂ),
          Continuous σ ∧ ∀ g, (σ g).trace = ((2 * height g) ^ k * f g : ℝ) := by
        induction k with
        | zero => exact ⟨_, _, _, ρ.hom, ρ.continuous, by simpa using e⟩
        | succ k h =>
          obtain ⟨m, _, _, σ, c, t⟩ := h
          refine ⟨_, _, _, tensor (SU2.subtype.comp toSU2) σ, continuous_tensor S3.equivSU2.continuous.subtype_val c, fun g => ?_⟩
          have : (pauli g).trace = 2 * height g := by simp [pauli, Complex.ext_iff, height, two_mul]
          simp [Matrix.trace_kronecker, t, toSU2_val, this]; ring
      obtain ⟨a, h⟩ := mean_trace c
      simp only [t, integral_complex_ofReal] at h
      exact ⟨a, by simp only [χ_one, one_mul]; exact mod_cast h⟩
    | more n a b =>
      obtain ⟨x, a⟩ := a k; obtain ⟨y, b⟩ := b (k + 1)
      exact ⟨y - x, by rw [integral_rec (by fun_prop), Int.cast_sub, ← a, ← b]; simp only [pow_succ', mul_assoc]⟩
  obtain ⟨n, z⟩ : ∃ n, ∫ g, χ n g * f g ∂dg ≠ 0 := by
    by_contra! z
    have zero (P : ℝ[X]) n : ∫ g, χ n g * (P.eval (height g) * f g) ∂dg = 0 := by
      induction P using Polynomial.induction_on generalizing n with
      | C a => simp [mul_left_comm _ a, integral_const_mul, z]
      | add P Q a b => simp only [eval_add, add_mul, mul_add]; rw [integral_add integrable integrable, a, b, add_zero]
      | monomial k a h =>
        obtain _ | n := n; · simp
        have := h (n + 2)
        rw [integral_rec (by fun_prop), h, sub_zero] at this
        rw [← mul_eq_zero_iff_left two_ne_zero, ← integral_const_mul, ← this]; congr 1; ext; simp; ring
    obtain ⟨F, d, q⟩ := have := rangeFactorization_surjective.compactSpace continuous_height.rangeFactorization
      descend continuous_height.rangeFactorization rangeFactorization_surjective c fun x y h => by simpa [e] using cl (congrArg Subtype.val h)
    have := rangeFactorization_surjective.compactSpace continuous_height.rangeFactorization
    obtain ⟨⟨_, P, _, rfl⟩, l⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ (polynomialFunctions_separatesPoints _) F d _ one_half_pos
    have := integral_mono (μ := dg) (f := fun g => (f g - P.eval (height g)) ^ 2) (g := fun _ => (1 / 2) ^ 2) integrable integrable fun g =>
      sq_le_sq.2 (by simpa [q, abs_sub_comm] using (l (rangeFactorization _ g)).le)
    rw [sq (by fun_prop), show ∫ g, P.eval (height g) * f g ∂dg = 0 by simpa using zero P 1] at this
    norm_num at this; linarith [show 0 ≤ ∫ g, P.eval (height g) * P.eval (height g) ∂dg from integral_nonneg fun _ => mul_self_nonneg _]
  obtain ⟨a, h⟩ := int n 0
  simp only [pow_zero, one_mul] at h
  have l : (1 : ℝ) ≤ a ^ 2 := mod_cast (sq_pos_iff (a := a)).2 (by simpa [h] using z)
  have := sq (P := fun g => a * χ n g) (by fun_prop)
  simp only [mul_mul_mul_comm _ (χ n _), mul_assoc, mul_left_comm (χ n _) (a : ℝ), integral_const_mul, orthonormal, h] at this
  rw [ite_eq_left ⟨trivial, by rintro rfl; simp at z⟩] at this
  have p : 0 ≤ ∫ g, (f g - a * χ n g) ^ 2 ∂dg := by positivity
  have v g : f g = a * χ n g := by
    have := (integral_eq_zero_iff_of_nonneg (μ := dg) (fun g => sq_nonneg (f g - a * χ n g)) integrable).1 (by linarith)
    simpa [sub_eq_zero] using congrFun ((Continuous.ae_eq_iff_eq dg (by fun_prop) continuous_zero).1 this) g
  have d : (ρ.dim : ℤ) = a * n := by have := e 1; simp [v, χ, height] at this; exact mod_cast this
  obtain rfl : a = 1 := by have := ρ.dim_pos; obtain rfl | rfl := sq_eq_one_iff.1 (show a ^ 2 = 1 by rify; linarith) <;> omega
  simp [e, v, show ρ.dim = n by omega]

variable {r : ℝ} (p : 0 ≤ r) (l : r < 1)
include p l

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {ν : Measure G}

omit p l

end GaussianFoundations.Laurent.Poisson
