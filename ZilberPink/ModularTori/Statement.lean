import Mathlib
import ZilberPink.Tori.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularTori

noncomputable section

def modularCoordinates {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def torusCoordinates {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def ModularTorusComplexPoints (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ ZilberPinkModularCurves.ComplexZeroSet q ∧ ∀ j : Fin n, torusCoordinates P j ≠ 0}

def defect (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | ZilberPinkModular.LiesInSpecialDimLe (modularCoordinates '' ModularTorusComplexPoints a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (ZilberPinkTori.relRank (torusCoordinates '' ModularTorusComplexPoints a n q) : ℤ)) - (ZilberPinkModular.transcendenceDimension q : ℤ)

end

end ModularTori
