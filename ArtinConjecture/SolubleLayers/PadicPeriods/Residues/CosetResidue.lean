import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Torus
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
variable {F G : (d → L.X) → C} {h : ℕ} {ρ σ : d → B.T} {a b c : d → WittVector p κ} {g : Matrix d d (WittVector p κ)}

@[simp] theorem cen_zero : L.cen (0 : d → 𝕠) = 0 := funext fun _ => zero_smul ..
variable (L d) in
abbrev rd (h : ℕ) : d → B.T := fun _ => L.rad h

theorem rad_rd : Rad (rd L d h) := rad_of_ann fun _ => ann_rad h
end ArtinSoluble.P.LubinTateResidues
