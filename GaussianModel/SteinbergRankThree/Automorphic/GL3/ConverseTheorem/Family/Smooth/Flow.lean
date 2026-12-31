import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory ComplexConjugate Topology Filter
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n r d d' : ℕ} {φ φ' : G k n → ℂ} {A A' : ℝ} {ι : Type*}

namespace Calculus

theorem mul_atInfinity (b : GL (Fin n) ℂ) (a : G k n) : atInfinity b * a = a * atInfinity ((infPart a)⁻¹ * b * infPart a) := by
  have := (commute_atInfinity b (g := a * (atInfinity (infPart a))⁻¹) (by simp)).eq
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul] at this
  simp only [this, map_mul, map_inv, mul_assoc]

open scoped Matrix.Norms.Operator

end Calculus
open Calculus

@[simp] theorem flow_zero (X : Lie n) : (flow X 0 : G k n) = 1 := by simp [flow]

theorem flow_add (X : Lie n) (s t : ℝ) : (flow X (s + t) : G k n) = flow X s * flow X t := by
  simp only [flow, ← map_mul]
  refine congrArg _ (Units.ext ?_)
  simpa [add_smul] using Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)

theorem flow_mul (X : Lie n) (t : ℝ) (a : G k n) : flow X t * a = a * flow (conjLie a X) t := by
  rw [flow, mul_atInfinity, flow]
  refine congrArg _ (congrArg _ (Units.ext ?_))
  simp only [Units.val_mul, IsUnit.unit_spec, ← Matrix.exp_units_conj', conjLie, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem derivs_nil (φ : G k n → ℂ) : derivs [] φ = φ := rfl
theorem derivs_append (L L') (φ : G k n → ℂ) : derivs (L ++ L') φ = derivs L (derivs L' φ) := by
  induction L with
  | nil => rfl
  | cons X L ih => simp only [List.cons_append, derivs, ih]

theorem derivs_mul_of_fixed (L) {χ : G k n → ℂ} (h : ∀ g a, χ (g * atInfinity a) = χ g) (φ : G k n → ℂ) :
    derivs L (χ * φ) = χ * derivs L φ := by
  induction L with
  | nil => rfl
  | cons X L ih => ext g; simp only [derivs, ih, Pi.mul_apply, flow, h, deriv_const_mul_field]

theorem derivs_smul (L) (c : ℂ) (φ : G k n → ℂ) : derivs L (c • φ) = c • derivs L φ :=
  derivs_mul_of_fixed L (χ := fun _ => c) (fun _ _ => rfl) φ

@[simp] theorem derivs_zero (L) : derivs L (0 : G k n → ℂ) = 0 := by simpa using derivs_smul L 0 (0 : G k n → ℂ)

theorem derivs_comp {p : G k r → G k n} {θ : Lie r → Lie n} (h : ∀ g X t, p (g * flow X t) = p g * flow (θ X) t) (L)
    (φ : G k n → ℂ) : derivs L (fun g => φ (p g)) = fun g => derivs (L.map θ) φ (p g) := by
  induction L with
  | nil => rfl
  | cons X L ih => simp only [derivs, ih, List.map_cons, h]

theorem derivs_right (L) (a : G k n) (φ : G k n → ℂ) : derivs L (right a φ) = right a (derivs (L.map (conjLie a)) φ) :=
  derivs_comp (p := (· * a)) (fun g X t => by rw [mul_assoc, flow_mul, mul_assoc]) L φ

theorem derivs_right_of_finite (L) {a : G k n} (ha : infPart a = 1) (φ : G k n → ℂ) :
    derivs L (right a φ) = right a (derivs L φ) := by
  rw [derivs_right, show conjLie a = id from funext fun X => by simp [conjLie, ha], List.map_id]

theorem _root_.AutomorphicGLn.Statement.Adelic.Fixed.derivs {H : Set (G k n)} (h : Fixed H φ) (hH : ∀ a ∈ H, infPart a = 1) (L) :
    Fixed H (derivs L φ) := fun a ha g => by
  have := derivs_right_of_finite L (hH a ha) φ
  rw [show right a φ = φ from funext (h a ha)] at this
  exact (congrFun this g).symm

theorem _root_.AutomorphicGLn.Statement.Adelic.HasLevel.derivs {e} (h : HasLevel e φ) (L) : HasLevel e (derivs L φ) :=
  Fixed.derivs h (fun _ ha => infPart_of_mem_Cong ha) L

theorem _root_.AutomorphicGLn.Statement.Adelic.IsLocal.derivs {v} (h : IsLocal v φ) (L) : IsLocal v (derivs L φ) := by
  induction L with
  | nil => exact h
  | cons X L ih => exact fun g g' e => congrArg (deriv · 0) (funext fun t => ih _ _ (e.mul .rfl))

end AutomorphicGLn.Family
