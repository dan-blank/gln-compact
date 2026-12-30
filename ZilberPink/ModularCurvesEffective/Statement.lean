import Mathlib
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.GeneralField.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open UpperHalfPlane ZilberPinkModularCurves

noncomputable section

def exponentialTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exponentialTower k x

def kap (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def IsCMValueDiscriminantLe (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = modularJ τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def Small {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (ZilberPinkModularCurves.C.RationalAdjoinTuple t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, IsCMValue (x i) → IsCMValueDiscriminantLe X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ IsCMValue (x i) → ModRel N (x i) (x k) → (N : ℝ) ≤ X

theorem tw_zero (x : ℕ) : exponentialTower 0 x = x := rfl
theorem tw_succ (k x : ℕ) : exponentialTower (k + 1) x = 2 ^ exponentialTower k x := rfl
end

end ModularCurvesEffective
