import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Statement
import AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums
import AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.SplitVariables
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.Defs

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU
variable {σ τ R : Type} [Fintype σ] [CommRing R]
def pr (P : MvPolynomial σ R) (S : MvPowerSeries σ R) : R := ∑ d ∈ P.support, P.coeff d * ((∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d S)
end MumfordTateTateForms.LU
