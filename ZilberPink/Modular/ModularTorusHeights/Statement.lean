import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.GeneralField.Statements
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights

open ZilberPinkModular

noncomputable section

def HeightMulLe : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → IsogenyEstimate.hgt (u * v) ≤ IsogenyEstimate.hgt u + IsogenyEstimate.hgt v

def HeightAddLe : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    IsogenyEstimate.hgt (u + v) - Real.log 2 ≤ IsogenyEstimate.hgt u + IsogenyEstimate.hgt v

def HeightZpowEq : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → IsogenyEstimate.hgt (u ^ m) = |(m : ℝ)| * IsogenyEstimate.hgt u

def LagrangeInterpolationHeightBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ IsogenyEstimate.hgt (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        IsogenyEstimate.hgt (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ ZilberPinkModularCurves.ModRel N x y

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), ZilberPinkModularCurves.ModRel N x y → IsAlgebraic ℚ x →
    IsogenyEstimate.hgt y ≤ C * (IsogenyEstimate.hgt x + Real.log (N : ℝ) + 1)

example : IsAlgClosed ZilberPinkModularCurves.Qb := inferInstance

end

end ZilberPinkModular.MixedModularTorusHeights
