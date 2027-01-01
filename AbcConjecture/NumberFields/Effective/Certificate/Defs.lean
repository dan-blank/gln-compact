import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

namespace AbcNumberFields.E.Cert

def mB (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def gE (N : ℕ) : ℕ := (N + 1) * N
def bC : ℕ := 6
def cC : ℕ := 22
def cA : ℕ := bC + 1 + 2 * cC
def s0 : ℕ := cA + 3
def mOf (l : ℕ) : ℕ := mB bC l
end AbcNumberFields.E.Cert
