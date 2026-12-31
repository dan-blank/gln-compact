import AbelianVarieties.PadicPeriodBound.GradedLattices.RowScalingBound
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.AffineMaps
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.SizeBounds
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Laws
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.InducedFiniteLevel


open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q
namespace Da
section
variable {G σ Q S S' : Type} [Group G] [CommRing S] [CommRing S']
variable [Fintype G] [Fintype σ] [Fintype Q]
variable [DecidableEq σ] [DecidableEq Q]
def bk (S σ : Type) [CommRing S] [DecidableEq σ] (k : Q → G) : Matrix (G × σ × Q) (G × σ × Q) S :=
  ∑ q, kr S (k q) ((1 : Matrix σ σ S) ⊗ₖ single q q 1)
end

section
variable {G σ Q : Type} [Group G] (m : ℕ)
def ea (G σ Q : Type) (m : ℕ) : G × σ × Q × Fin m ≃ (G × σ × Q) × Fin m :=
  ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2), fun _ => rfl, fun _ => rfl⟩
def Ψ (A : Matrix (G × σ × Q) (G × σ × Q) (PowerSeries ℂ)) : Matrix (G × σ × Q × Fin m) (G × σ × Q × Fin m) ℂ :=
  (toeplitzJetMatrix m A).submatrix (ea G σ Q m) (ea G σ Q m)
variable [Fintype G] [Fintype σ] [Fintype Q] [DecidableEq σ] [DecidableEq Q]
variable [DecidableEq (G × σ × Q)] [DecidableEq (G × σ × Q × Fin m)]
end
end Da
end PeriodBoundGradedLattices
