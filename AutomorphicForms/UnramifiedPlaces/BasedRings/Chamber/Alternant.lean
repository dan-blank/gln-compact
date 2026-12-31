import AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.SymmetricGroup
open Classical
noncomputable section
namespace UnramifiedPlaces.ChamberAlternants
variable {n : ℕ}
def rho (n : ℕ) : WeightLattice n := fun i => (i.rev : ℕ)
def alt (η : WeightLattice n) : WeightLaurentPolynomials n := ∑ w : Equiv.Perm (Fin n), (w.sign : ℤ) • tm (η ∘ w.symm)
end UnramifiedPlaces.ChamberAlternants
