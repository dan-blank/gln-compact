import Mathlib
import ZilberPink.ModularCurvesEffective.Statement
import ZilberPink.ModularCurves.Analysis.Statements
import ZilberPink.ModularCurves.LocalCount.Statements
import ZilberPink.ModularCurves.Counting.Statements
import ZilberPink.ModularCurves.GeneralField.ReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open Metric Polynomial ZilberPinkModularCurves

noncomputable section

def Big (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (exponentialTower k M : ℝ)

def BiDeg (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def dC (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def N2 (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
end

end ModularCurvesEffective
