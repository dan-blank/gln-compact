import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Torus
import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Taylor
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ
variable {F G : (d → L.X) → C} {ρ : d → B.T} {z w : d → (d → L.X) → C}

end ArtinSoluble.P.LubinTateResidues
