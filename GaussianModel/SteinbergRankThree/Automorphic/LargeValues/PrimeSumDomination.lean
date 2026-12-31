import GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.CriticalLineIntegral
import GaussianModel.RankTwo.Automorphic.Twists.RieszMeans
import GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues
import GaussianModel.RankTwo.Automorphic.Ideals.MeanSquare

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Automorphic IsDedekindDomain.HeightOneSpectrum
open Complex (I)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {A : Series S} {φ : ℝ → ℝ} {a : Place F → ℂ} {L y : ℝ}

def atPrimes (a : Place F → ℂ) : Ideal (𝓞 F) → ℂ := Function.extend asIdeal a 0

@[simp] theorem atPrimes_apply (v : Place F) : atPrimes a v.asIdeal = a v := asIdeal_injective.extend_apply ..

end SteinbergRankThree.Analysis.Detect
