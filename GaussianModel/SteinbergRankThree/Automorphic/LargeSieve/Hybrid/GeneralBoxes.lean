import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic
import GaussianModel.RankTwo.Automorphic.FourthMoment.LargeSieve.Main

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Hybrid

open NumberField Finset Module Automorphic.Fourth.Large
open Units.dirichletUnitTheorem (w₀)
open Real (exp log)
open scoped Classical

variable {F J : Type} [Field F] [NumberField F] {𝔞 : Ideal (𝓞 F)}

abbrev Label (F : Type) [Field F] := (_ : Ideal (𝓞 F)) × (𝓞 F → ℂ)

def label (ψ : Hecke F) : Label F := ⟨ψ.𝔪, ψ.fin⟩

variable (F) in
def labels (Q : ℝ) : Finset (Label F) := (ideals F Q).sigma Automorphic.Fourth.chars

variable [IsTotallyReal F]

end SteinbergRankThree.Analysis.Sieve.Hybrid
