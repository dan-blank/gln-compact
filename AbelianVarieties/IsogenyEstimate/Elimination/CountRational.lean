import AbelianVarieties.IsogenyEstimate.Elimination.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E.EliminationCoefficientCount

open MvPolynomial MonomialOrder

noncomputable section

abbrev mo (n : ℕ) : MonomialOrder (Fin n) := MonomialOrder.degLex (σ := (Fin n)ᵒᵈ)

end

end IsogenyEstimate.E.EliminationCoefficientCount
