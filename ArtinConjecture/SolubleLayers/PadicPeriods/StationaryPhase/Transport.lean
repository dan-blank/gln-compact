import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Local
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.NoncommutativeSeries
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.ClassicalVectors

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.Main
open LT ConjugationScalar
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] [DecidableEq κ]
  (L : Cover B f κ) {d : Type} [Fintype d] [DecidableEq d] {ν : Type} [Fintype ν] [DecidableEq ν]
  {𝔅 : Type} [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] (O : Order p d κ 𝔅) {D : ℕ}

def pull (n : ℕ) (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ) (Φ : (d → WittVector p κ) → Mon d D → C)
    (x : d → WittVector p κ) : Mon d D → C := sym D (g⁻¹.map (B.type L.τ₀ n)) *ᵥ Φ (g *ᵥ x + b)

variable {L} {n : ℕ} (h7 : 7 ≤ p)

variable {O} {U : 𝔅ˣ → Matrix ν ν C} {Φ : Mon d D → 𝔅 → Matrix ν ν C}

include h7
end
end ArtinSoluble.P.Phase.Main
