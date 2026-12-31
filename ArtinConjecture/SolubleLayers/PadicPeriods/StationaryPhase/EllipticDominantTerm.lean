import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BallAction

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ]
open LevelWeights

variable (p f d) in
structure _root_.ArtinSoluble.P.Phase.Weight where
  W : Idx p d → ℝ
  α₀ : Idx p d
  θ : ℝ
  ε : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1
  ε_pos : 0 < ε
  pos : ∀ β, 0 < W β
  le : ∀ β, W β ≤ 1
  small : ∀ δ > 0, ∀ i, ∃ n, ∀ β, δ ≤ W β → lev (β.1 i) ≤ n
  large : ∃ c > 0, ∀ k (β : Idx p d), (∀ i, lev (β.1 i) ≤ f * k) → c * ε ^ k ≤ W β

def _root_.ArtinSoluble.P.Phase.Weight.Elliptic (w : Weight p f d) (N : Idx p d → ℝ) (A : Letter d κ → Idx p d → Idx p d → R) : Prop :=
  ∀ α ≠ w.α₀, ∃ (l : κˣ → Letter d κ) (α' : Idx p d) (c : κˣ → R),
    (∀ a, ‖c a‖ * N α' * w.ε ^ ((l a).2.1 + 1) ≤ w.θ * w.W α * N α) ∧
    ∀ β, ‖∑ a, c a * (A (l a) α' β - if α' = β then 1 else 0) - if α = β then 1 else 0‖ * N β * w.W β ≤ w.θ * w.W α * N α

end
end ArtinSoluble.P.Phase.LT
