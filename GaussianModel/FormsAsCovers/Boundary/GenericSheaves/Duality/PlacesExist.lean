import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Main
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Algebra.FinitePlaces
import GaussianModel.FormsAsCovers.ShtukaGraph.BoundaryPlaces

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.Limit NumberField Filter FormsAsCovers.Tests.Global
open _root_.FormsAsCovers.Graph

variable {n m : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type}

structure IsSharp [Divisors P] [HasField m] [IsPrincipalIdealRing (𝓞 (Fld m))] (Ω : Set P) (c : P → Chain n) (d : P → Chain m) : Prop where
  chains : IsChains c
  dets : IsChains d
  finite : ∀ p ∈ Ω, Graph.IsFinite (c p) ∧ Graph.IsFinite (d p)
  tropical : ∀ p ∈ Ω, Tube.Tropical (c p) (graph (d p))
  whole (p : P) : Bars.Whole (c p)
  lower : ∃ a : GL (Fin n) ℚ, (∀ i j, Bars.block i ≠ Bars.block j → a i j = 0) ∧ ∀ g (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → 0 ≤ ψ →
    0 < ψ (-RamanujanBound.Change.detPos g) → ∃ ε > 0, ∃ R, ∀ p ∈ Ω, ∀ x, Bars.Long ((𝔸.ratGL a * resGL n g) • c p) ε 2 x → x ≤ R * band (d p) ψ

variable [NeZero n]

variable [IsGauss (Fld n)]

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {J : Joined L n} (two : 2 ≤ frank n)
include two

end FormsAsCovers.Boundary.Long.Mirror
