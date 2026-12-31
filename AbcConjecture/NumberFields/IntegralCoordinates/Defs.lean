module
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

def cTh (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormCoeffConst (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def integralCoordDegreeBound (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormCoeffConst k + cTh k)
end AbcNumberFields
