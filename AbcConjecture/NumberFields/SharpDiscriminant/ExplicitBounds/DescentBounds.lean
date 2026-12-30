module
public import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds

def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
