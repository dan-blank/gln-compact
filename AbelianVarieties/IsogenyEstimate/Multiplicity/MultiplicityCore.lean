import AbelianVarieties.IsogenyEstimate.Multiplicity.MatrixSeries
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.GenericPointDerivations

open MvPolynomial IsogenyEstimate IsogenyEstimate.M IsogenyEstimate.M.MatrixSeries

noncomputable section

section Ev
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (FiveVariablePolynomialRing ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

omit hQ in
theorem ev_sub (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (FiveVariablePolynomialRing ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

end Ev

end

end IsogenyEstimate.M.GenericPointDerivations
