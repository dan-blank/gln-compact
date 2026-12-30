import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot G d e))
    (β : ℂ → Tot G d e) : Prop where
  an : AnalyticOnNhd ℂ β UpperHalfPlaneSet₃
  mem : ∀ u ∈ UpperHalfPlaneSet₃, β u ∈ S
  tame : ∃ C : ℝ, ∀ u ∈ UpperHalfPlaneSet₃, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def Expo (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

end HypothesesPart1.AS
