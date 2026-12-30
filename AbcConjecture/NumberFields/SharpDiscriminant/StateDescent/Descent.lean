module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Monotonicity
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Shear

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
open MvPolynomial IntermediateField

def descentB1 (b : ℕ) : ℕ := b + b * (b + 1)

def descentB3 (b : ℕ) : ℕ := descentB1 b + b * descentB1 b + 1

def descentB5 (b : ℕ) : ℕ := (b * b + 1) * descentB3 b + (b * b + 1) + 1

def descentB0 (b : ℕ) : ℕ := descentB1 b * b + b + descentB3 b

def descentBound (b : ℕ) : ℕ :=
  b * (b * b * (descentB0 b + descentB5 b) + b * b) + 3 * b + (descentB1 b * b + b)

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
