import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open MeasureTheory Filter Topology Finset ComplexConjugate
open Complex (I)
open scoped FourierTransform SchwartzMap Real

def expMulI₂ (x : ℝ) : ℂ := Complex.exp (x * I)

@[simp] theorem norm_expMulI₂ (x) : ‖expMulI₂ x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
@[simp] theorem expMulI_zero₂ : expMulI₂ 0 = 1 := by simp [expMulI₂]
@[fun_prop] theorem continuous_expMulI₂ : Continuous expMulI₂ := by unfold expMulI₂; fun_prop

def hat (f : ℝ → ℝ) (x : ℝ) : ℂ := ∫ ξ, f ξ * expMulI₂ (ξ * x)

theorem integrable_mul_additiveCharacter {f : ℝ → ℂ} (h : Integrable f) (x : ℝ) : Integrable fun ξ => f ξ * expMulI₂ (ξ * x) :=
  h.mul_bdd (c := 1) (by fun_prop) (by simp)

structure HasPlateauTransform (r R : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  integrable : Integrable f
  one (x) : |x| ≤ r → hat f x = 1
  zero (x) : R ≤ |x| → hat f x = 0

variable {r R : ℝ} {f : ℝ → ℝ}

theorem HasPlateauTransform.cos (h : HasPlateauTransform r R f) {a : ℝ} (p : 0 ≤ a) : HasPlateauTransform (r - a) (R + a) fun ξ => f ξ * Real.cos (a * ξ) := by
  have e (x) : hat (fun ξ => f ξ * Real.cos (a * ξ)) x = (hat f (x + a) + hat f (x - a)) / 2 := by
    have i := integrable_mul_additiveCharacter (f := (f ·)) h.integrable.ofReal
    rw [hat, hat, hat, ← integral_add (i _) (i _), ← integral_div]
    congr 1; ext ξ; simp only [expMulI₂, mul_add, sub_eq_add_neg]; push_cast
    simp only [Complex.cos, add_mul, Complex.exp_add]; ring_nf
  refine ⟨h.continuous.mul (by fun_prop), h.integrable.mul_bdd (c := 1) (by fun_prop) (by simp [Real.abs_cos_le_one]), fun x l => ?_, fun x l => ?_⟩
  · rw [e, h.one, h.one] <;> grind
  · rw [e, h.zero, h.zero] <;> grind

theorem HasPlateauTransform.pow (h : HasPlateauTransform r R f) {a : ℝ} (p : 0 ≤ a) (n : ℕ) : HasPlateauTransform (r - n * a) (R + n * a) fun ξ => f ξ * Real.cos (a * ξ) ^ n := by
  induction n with
  | zero => simpa
  | succ n k => convert k.cos p using 1 <;> push_cast <;> ring_nf

theorem HasPlateauTransform.mono (h : HasPlateauTransform r R f) {r' R'} (a : r' ≤ r) (b : R ≤ R') : HasPlateauTransform r' R' f :=
  ⟨h.continuous, h.integrable, fun x l => h.one x (l.trans a), fun x l => h.zero x (b.trans l)⟩

def growth (ξ : ℝ) : ℝ := (1 + |ξ|) ^ (2 / 3 : ℝ)

@[fun_prop] theorem continuous_growth : Continuous growth := Continuous.rpow_const (by fun_prop) (by norm_num)

structure Window (w : ℝ) (f : ℝ → ℝ) : Prop extends HasPlateauTransform w (4 * w) f where
  decay (K : ℝ) : Integrable fun ξ => |f ξ| * Real.exp (K * growth ξ)

end SteinbergRankThree.Analysis.Blocks
