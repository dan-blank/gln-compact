import AbcConjecture.NumberFields.Calculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def C2b : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → iteratedQuadraticBound l M ≤ iteratedQuadraticBound l' M') ∧
  ∀ l M, iteratedQuadraticBound l M ≤ (8 * M + 8) ^ (3 ^ l)

end AbcNumberFields.BlockC
