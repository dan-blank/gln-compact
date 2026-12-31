module
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality IsDedekindDomain
open AbcFoundations.WittJets.PrimeClasses (ex)

abbrev Letter (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

end AbcNumberFields.BinaryForm
