import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.ShortPolynomials

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset Filter Topology Classical
open Automorphic (mem_primes mem_ideals two_le_pnorm)

variable {F : Type} [Field F] [NumberField F] {Z : ℝ} {c : Place F → ℕ → ℂ}

variable (F) in
def powers (Z : ℝ) : Finset (Σ _ : Place F, ℕ) := (primes F Z).sigma fun v => {k ∈ Icc 1 ⌊Z⌋₊ | (pnorm v : ℝ) ^ k ≤ Z}

def full (c : Place F → ℕ → ℂ) (Z : ℝ) (ψ : Hecke F) : ℂ := ∑ x ∈ powers F Z, c x.1 x.2 * ψ.χ x.1.asIdeal ^ x.2

variable [HasSieve F] (S : Finset (Place F)) (B : ℝ)

end SteinbergRankThree.Analysis.Phase
