import AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.DominantWeights
open Classical
noncomputable section
namespace UnramifiedPlaces.ChamberAlternants
variable {n : ℕ}
def gl (n : ℕ) : ChamberGroup n where
  W := Equiv.Perm (Fin n)
  ac := { smul w η := η ∘ w.symm, one_smul _ := rfl, mul_smul _ _ _ := rfl, smul_zero _ := rfl, smul_add _ _ _ := rfl }
  fa := gl0.1
  J := Option (Fin n)
  l j := j.elim (-∑ i, Pi.evalAddMonoidHom _ i) fun j => ∑ i ∈ Finset.Iic j, Pi.evalAddMonoidHom _ i
  dom := gl0.2.1
  rho := gl0.2.2.1
  bd := gl0.2.2.2.1
def tv (i : Fin n) : WeightLaurentPolynomials n := tm (Pi.single i 1)
def es (n k : ℕ) : WeightLaurentPolynomials n := (Finset.univ.val.map tv).esymm k
def van (n : ℕ) : WeightLaurentPolynomials n := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (tv i - tv j)
end UnramifiedPlaces.ChamberAlternants
