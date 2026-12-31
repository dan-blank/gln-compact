import AbelianVarieties.PadicPeriodBound.GradedLattices.CuspedLatticeOperators


open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q
namespace Da
variable {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ} (Cr : Carrier n j) {S S' : Type} [CommRing S] [CommRing S']

def sm (i : Cr.ι) (v : Fin n → S) : Matrix Cr.R Cr.R S := 1 + ∑ b, v b • (Cr.A i b).map (Int.cast : ℤ → S)
end Da
end PeriodBoundGradedLattices
