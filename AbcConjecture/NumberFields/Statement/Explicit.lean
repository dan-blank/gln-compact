module
public import AbcConjecture.NumberFields.Foundations.Statement

@[expose] public section

namespace AbcVojtaHyperbolicity

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcVojtaHyperbolicity
