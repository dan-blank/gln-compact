import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Substitution

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
open MvPolynomial Aff
variable {R Cl C' : Type} [Fintype R] [DecidableEq R] [Fintype Cl] [Fintype C'] {T : ℕ}

section Jet
variable {n : ℕ} (a : Fin n → Matrix R R ℤ)
def fam {S : Type} [CommRing S] (Cl : Type) (α : Fin n → S) : Aff R Cl S := lin (1 + ∑ i, α i • intCastMatrix₂ S (a i))
end Jet

end Ta

end HeightLimitLattices
