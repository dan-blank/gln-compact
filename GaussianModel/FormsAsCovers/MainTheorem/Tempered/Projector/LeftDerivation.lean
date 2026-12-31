import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.PhaseWeights
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.EulerDerivative

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Matrix MeasureTheory
open Finset hiding mk
open Complex (I)
open scoped ContDiff

variable {n : ℕ} {x : Point n} {c d : ℤ} {A : FormOperator n} {T : ℝ → FormOperator n} {X : ℕ → ℝ → FormOperator n}

namespace BumpWithPhaseWeight

variable (φ : BumpWithPhaseWeight n)

theorem fderiv_eq {u : ℂ} (o : ‖u‖ = 1) (v w) : fderiv ℝ φ.1 (u • v) (u • w) = u ^ φ.w * fderiv ℝ φ.1 v w := by
  have d := φ.smooth.differentiable (by simp)
  simp only [← (d _).lineDeriv_eq_fderiv, lineDeriv, smul_comm _ u, ← smul_add, φ.spin u o, deriv_const_mul_field]

def step (j : ℤ) (φ : BumpWithPhaseWeight n) : BumpWithPhaseWeight n :=
  ⟨⟨fun v => j * φ.1 v + φ.euler v, (contDiff_const.mul φ.smooth).add φ.euler.smooth, φ.compact.mul_left.add φ.euler.compact⟩, φ.w, fun u o v => by
    simp only [Bump.euler, φ.spin u o, φ.fderiv_eq o]; ring⟩

def tower (j : ℤ) (i : ℕ) (R : ℝ) : FormOperator n := (R : ℂ) ^ j • mollify ((step j)^[i] φ).1 R

end BumpWithPhaseWeight

inductive Tower (c : ℤ) : (ℕ → ℝ → FormOperator n) → Prop
  | mono {j : ℤ} (φ : BumpWithPhaseWeight n) {A : FormOperator n} : j ≤ c → A ∈ ops n → Tower c fun i R => φ.tower j i R * A
  | zero : Tower c 0
  | add {X Y : ℕ → ℝ → FormOperator n} : Tower c X → Tower c Y → Tower c (X + Y)

end FormsAsCovers.Summit.Tempered.Leaf
