import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.EllipticDominantTerm
import ForMathlib.Compatibility.MemLp

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ] [CompleteSpace R] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
  {𝔼 : Type} [NormedAddCommGroup 𝔼] [Module R 𝔼] [IsBoundedSMul R 𝔼] [CompleteSpace 𝔼] [IsUltrametricDist 𝔼]
  {ν : Type} [Fintype ν]

def Tri (S : Finset d) (g : Matrix d d (WittVector p κ)) : Prop :=
  (∀ i, IsUnit (g i i)) ∧ ∀ i j, j ≠ i → (i ∉ S ∧ j ∈ S) ∨ (p : WittVector p κ) ∣ g i j

end
end ArtinSoluble.P.Phase.LT
