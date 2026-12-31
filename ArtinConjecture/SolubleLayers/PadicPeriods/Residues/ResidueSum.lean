import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueTheorem
import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueIndependence
import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.TransformationLaw
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Lipschitz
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
variable {F G : (d → L.X) → C} {h : ℕ} {Ψ : (d × Fin (f - 1) → C) → C}

def rep (b : d → TruncatedWittVector p h κ) : d → 𝕠 := fun i => (b i).out

@[simp] theorem truncate_rep (b : d → TruncatedWittVector p h κ) (i) : WittVector.truncate h (rep b i) = b i := (b i).truncateFun_out

end ArtinSoluble.P.LubinTateResidues
