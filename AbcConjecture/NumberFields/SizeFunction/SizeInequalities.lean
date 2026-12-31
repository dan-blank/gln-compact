import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Sized
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

class Size where
  sz : ℕ → ℕ
  big : ∀ k, 100 * k ^ 3 + 24 ≤ sz k

variable [Size]

end AbcNumberFields.BlockC.Sized
