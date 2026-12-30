import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.Auxiliary

def upper (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def meanPoleCostConditions (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def Room (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * meanPoleCostConditions m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

abbrev Pole (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < upper p x.2.1}

end AbcNumberFields.Auxiliary
