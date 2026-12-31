module
public import AbcConjecture.NumberFields.BinaryForm.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

abbrev depOne (r m : ℕ) : Letter r → ℕ := fun _ => m + 1

end AbcNumberFields.BinaryForm.AlgebraAtPrime
