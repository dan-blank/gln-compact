import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.NeumannSeries
import ArtinConjecture.SolubleLayers.PadicPeriods.TestVector

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] {ν : Type} [Fintype ν] [DecidableEq ν]
  {𝔅 : Type} [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] (O : Order p d κ 𝔅)

theorem Tri.of_dvd {g : Matrix d d (WittVector p κ)} (hg : ∀ i j, (p : WittVector p κ) ∣ (g - 1) i j) : Tri ∅ g := by
  refine ⟨fun i => ?_, fun i j h => .inr (by simpa [h.symm] using hg i j)⟩
  have := hg i i
  rw [p_dvd_iff, Matrix.sub_apply, map_sub, sub_eq_zero] at this
  rw [isUnit_iff, this]; simp

theorem Tri.one : Tri ∅ (1 : Matrix d d (WittVector p κ)) := .of_dvd (by simp)

end
end ArtinSoluble.P.Phase.LT
