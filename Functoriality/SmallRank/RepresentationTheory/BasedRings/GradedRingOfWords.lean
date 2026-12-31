import Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
def blockDegrees {n r : ℕ} (bk : Fin n → Fin r) (w : W n) : Fin r → ℤ := fun i => ∑ j with bk j = i, w j
structure BlockLocalParameterData {R B : Type} [CommRing R] (D : Dat R B) (n r : ℕ) (ι : Type) where
  bk : Fin n → Fin r
  π : Fin r → B
  deg : B → Fin r → ℤ
  rk : B → ℕ
  α : ι → Fin n → ℂˣ
  ψ : ι → B → Multiset ℂ
  hπ : D.π = ∑ i, D.b (π i)
  unit : ∀ p i, ‖(α p i : ℂ)‖ = 1
  card : ∀ p ρ, (ψ p ρ).card = rk ρ
  pos : ∀ ρ, 0 < rk ρ
  one : ∀ p, ψ p D.o = {1}
  mul : ∀ p a c, tn (ψ p a) (ψ p c) = (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ p e
  ψπ : ∀ p i, ψ p (π i) = (Finset.univ.filter fun j => bk j = i).val.map fun j => (α p j : ℂ)
  dual : ∀ p a, ψ p (D.d a) = (ψ p a).map conj
  degπ : ∀ i, deg (π i) = Pi.single i 1
  degOne₂ : deg D.o = 0
  degDual : ∀ a, deg (D.d a) = -deg a
  degm : ∀ a c e, D.b.repr (D.b a * D.b c) e ≠ 0 → deg e = deg a + deg c
section
variable {n r : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} (L : BlockLocalParameterData D n r ι) (k : R →+* IntLaurentPolynomialRing n) (bk' : Fin n → Fin r)
def BlockLocalParameterData.Hom : Prop := (∀ ρ, mass (k (D.b ρ)) = L.rk ρ ∧ ∀ w, (k (D.b ρ)).coeff w ≠ 0 → blockDegrees bk' w = L.deg ρ) ∧
  ∀ i, k (D.b (L.π i)) = ∑ j with bk' j = i, laurentMonomial₃ (er j)
end
end SchurFunctorLifts
end
end
