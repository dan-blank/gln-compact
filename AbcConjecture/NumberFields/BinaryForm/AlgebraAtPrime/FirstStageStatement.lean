module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion
public import AbcConjecture.NumberFields.BinaryForm.LevelZero

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def oneCap (q r s l m κ : ℕ) : ℕ := sizeBound 1 q r s l m κ / 16

end AbcNumberFields.BinaryForm.AlgebraAtPrime
