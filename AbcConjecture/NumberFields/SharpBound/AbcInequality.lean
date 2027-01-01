import AbcConjecture.NumberFields.Elimination.Bounds
import AbcConjecture.NumberFields.Foundations.LiouvilleRule
import AbcConjecture.NumberFields.Foundations.Statement

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.Sharp
open AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

abbrev Place (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

end AbcNumberFields.Sharp
