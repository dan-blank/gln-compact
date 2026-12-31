import Mathlib
namespace AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
open Matrix
noncomputable section
structure as_S (K L : Type) [Field K] [Field L] [TopologicalSpace L] (n : ℕ) where
  κ : K →+* L
  th : Fin n → L
  D : Fin n → L → L
  cont : ∀ j, Continuous (D j)
  add : ∀ j x y, D j (x + y) = D j x + D j y
  mul : ∀ j x y, D j (x * y) = x * D j y + y * D j x
  cst : ∀ j c, D j (κ c) = 0
  auxiliaryDerivationDatum : ∀ j i, D j (th i) = if i = j then 1 else 0
variable {K L L' : Type} [Field K] [Field L] [TopologicalSpace L] [IsTopologicalRing L] [Field L'] [TopologicalSpace L']
  [IsTopologicalRing L'] {n : ℕ}
variable (S : as_S K L n)
end
end AbsoluteGrothendieck.DeterminantFactorization.AssociativityEquation
