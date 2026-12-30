module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open Polynomial NumberField Height Module

def stateZeroBound (b : ℕ) : ℕ := b * (b + 6) + 1

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
