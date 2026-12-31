import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.IsolatingDivisor
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Statement
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.TubeBounds

namespace FormsAsCovers.Infinity.True.Single

open Grand NumberField Filter Topology Set
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsGauss base)
open FormsAsCovers.Tube (view)
open Near.Copy (IsWhole isWhole)
open Polar (HasLabel large)
open scoped ContDiff

variable {P Q : Type} {Y : Tests.Space P}

theorem isFactor_iff {F : Norm.Fibre Y} {g} : IsFactor Y F.z F.H g ↔ g ∈ F.coords := by
  refine ⟨fun ⟨R, one, a, b, c⟩ => ?_, fun ⟨⟨A, _, a⟩, ⟨B, _, b⟩, C, _, c⟩ =>
    ⟨1 + A + B + C, by linarith, fun p => by linarith [a p], b.mono (by linarith), c.mono (by linarith)⟩⟩
  have p := zero_le_one.trans one
  exact ⟨⟨R, p, a⟩, ⟨R, p, b⟩, R, p, c⟩

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Divisors P] [Divisors Q] {pr : P → Pair n} {S : Set P} {φ : P → Q} {c : Q → Chain (base n)}
  [NeZero n] [IsGauss (Fld n)] (h : LiesOver pr S φ c) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K : Patch.Complexify n k}
  {K' : Patch.Complexify (base n) 1} (rot : K'.rot = Graph.GraphBandOrders.acting (base n) i) {y : ℝ} {δ₀ : ℂ} (inPhasePairs : ∀ p, pr p ∈ Phase.inPhasePairs K K' y δ₀)
include h hi two rot inPhasePairs

end FormsAsCovers.Infinity.True.Single
