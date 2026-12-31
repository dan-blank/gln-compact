import GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import GaussianModel.Foundations.Hecke.LFunctions.Growth

noncomputable section
namespace Automorphic.Twists
open Complex Set Filter GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors GaussianFoundations.HeckeCharacters₂ ComplexConjugate
open scoped Real
variable {z w s μ : ℂ}

variable {ι : Type} [Fintype ι] {r : ℝ} {ν : ι → ℂ}

def gamma (r : ℝ) (ν : ι → ℂ) (s : ℂ) : ℂ := exp (r * s) * ∏ i, Gammaℝ (s + ν i)

def ratio (r : ℝ) (ν : ι → ℂ) (s : ℂ) : ℂ := conj (gamma r ν (1 - conj s)) * (gamma r ν s)⁻¹

end Automorphic.Twists
