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
structure ExactSatakeClassSystem (ι : Type) (q : ι → ℝ) where
  C : Type
  rk : C → ℕ
  sa : C → ι → Multiset ℂ
  one : C
  dual : C → C
  ten : C → C → Multiset C
  card : ∀ A v, (sa A v).card = rk A ∧ ∀ z ∈ sa A v, ‖z‖ = 1
  pos : ∀ A, 0 < rk A
  one_sa : ∀ v, sa one v = {1}
  dual_sa : ∀ A v, sa (dual A) v = (sa A v).map conj
  tensor_satake : ∀ A B v, (ten A B).bind (sa · v) = tn (sa A v) (sa B v)
  orth : ∀ A B, CyclicBaseChange.A.Mean q (fun v => (sa A v).sum * conj (sa B v).sum) (if A = B then 1 else 0)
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
