import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.FiniteDepthBounds
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.Defs
import GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.DeterminantPhase

namespace FormsAsCovers.Infinity.True.Single

open Grand NumberField Filter Topology
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsDivisor IsGauss base)
open FormsAsCovers.Tube (view)
open Polar (HasLabel)

noncomputable def sect (v : ℂ × ℝ) : ℂ := v.1 ^ 4 / ((‖v.1‖ ^ 2 * (1 + v.2 ^ 2)) ^ 5 : ℝ)

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n} {S : Set P} {φ : P → Q} {c : Q → Chain (base n)}

variable [NeZero n] [IsGauss (Fld n)] (h : LiesOver pr S φ c) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K : Patch.Complexify n k}
  {K' : Patch.Complexify (base n) 1} (rot : K'.rot = Graph.GraphBandOrders.acting (base n) i) {y : ℝ} {δ₀ : ℂ} (inPhasePairs : ∀ p, pr p ∈ Phase.inPhasePairs K K' y δ₀)
include h hi two rot inPhasePairs

end FormsAsCovers.Infinity.True.Single
