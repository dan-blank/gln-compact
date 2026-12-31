import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Statements.CuspForms.Statement
import Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
structure Loc {R B : Type} [CommRing R] (D : Dat R B) (n : ℕ) (ι : Type) where
  π : B
  deg : B → ℤ
  rk : B → ℕ
  α : ι → Fin n → ℂˣ
  ψ : ι → B → Multiset ℂ
  hπ : D.π = D.b π
  unit : ∀ p i, ‖(α p i : ℂ)‖ = 1
  card : ∀ p ρ, (ψ p ρ).card = rk ρ
  pos : ∀ ρ, 0 < rk ρ
  one : ∀ p, ψ p D.o = {1}
  mul : ∀ p a c, tn (ψ p a) (ψ p c) = (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ p e
  ψπ : ∀ p, ψ p π = Finset.univ.val.map fun i => (α p i : ℂ)
  dual : ∀ p a, ψ p (D.d a) = (ψ p a).map conj
  degπ : deg π = 1
  degOne₂ : deg D.o = 0
  degDual : ∀ a, deg (D.d a) = -deg a
  degm : ∀ a c e, D.b.repr (D.b a * D.b c) e ≠ 0 → deg e = deg a + deg c
section
variable {n : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} (L : Loc D n ι) (k : R →+* IntLaurentPolynomialRing n)
def Loc.Hom : Prop := ∀ ρ, mass (k (D.b ρ)) = L.rk ρ ∧ ∀ w, (k (D.b ρ)).coeff w ≠ 0 → ∑ i, w i = L.deg ρ
end
def JacquetShalikaBound₃ (q : ℝ) (a : Multiset ℂ) : Prop := (∀ z ∈ a, z ≠ 0 ∧ ‖z‖ ^ 2 < q ∧ ‖z⁻¹‖ ^ 2 < q) ∧ a.map conj = a.map (·⁻¹)
end SchurFunctorLifts
end
end
section
open NumberField
namespace SchurFunctorLifts
def SatakeParameterUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F) v a b, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v f.φ b → a = b
end SchurFunctorLifts
end
