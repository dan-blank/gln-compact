import GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans
import GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Real Polynomial
open Automorphic (Residue primeWeight primeWeight_nonneg mem_primes pnorm_pos onPrimes)
variable {F : Type} [Field F] [NumberField F] {g : Place F → ℂ} {r : ℂ} {C : ℝ}

def Abel (g : Place F → ℂ) (φ : ℝ → ℝ) (r : ℂ) : Prop := ∃ A : ℝ → ℂ, Tendsto A atTop (𝓝 r) ∧
  ∀ x > 1, HasSum (fun v => ((log x)⁻¹ * primeWeight v * φ (exp (-(log (pnorm v) / log x))) : ℝ) * g v) (A x)

end SteinbergRankThree.Analysis.Image
