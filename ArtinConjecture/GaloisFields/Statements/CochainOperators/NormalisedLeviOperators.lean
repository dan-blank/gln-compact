import Mathlib
import ArtinConjecture.GaloisFields.Statements.CochainOperators.Commutation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section p5
variable {B : Base} {D : Datum B}
def lowestWeightEigenvalueAt (lam : RegularWeightTuple D) (w : PlP D) (i : ℕ) (π : w.1.adicCompletion D.K) : Ql B.p :=
  ∏ᶠ (f : Fac D) (_ : f.1 = w), f.2.1 (cast (by rw [‹f.1 = w›]) π) ^ (∑ k : Fin D.N, if k.val < i then lam.l f.tau k else 0)
def IsPartialUniformiserDiagonal (w : PlP D) (i : ℕ) (π : w.1.adicCompletion D.K) (g : PadicGeneralLinearProduct D) : Prop :=
  (∀ w', w' ≠ w → g w' = 1) ∧ (g w).val = Matrix.diagonal fun j => if j.val < i then (if Str D w.1 then π else π⁻¹) else 1
variable (D)
def normalisedDiagonalAction (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (w : RamanujanSelberg.Pl D.K) (i : ℕ) (π : w.adicCompletion D.K) :
    LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞 :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then
    scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (lowestWeightEigenvalueAt (basic D) ⟨w, h⟩ i π)⁻¹ (Classical.epsilon (IsPartialUniformiserDiagonal ⟨w, h⟩ i π)) else 0
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def IsPartialUpOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (i : ℕ) (π : w.adicCompletion D.K)
    (A : M →ₗ[R] M) (ψ : FuR D U ρ ⟶ FuR D U ρ) : Prop :=
  IsUnif π ∧ ∀ t, IsLocAt D w (Matrix.diagonal fun j => if j.val < i then (if Str D w then π else π⁻¹) else 1) t →
    IsDoubleCosetOperatorOnReps D U ρ t A ψ
end p5
end ArtinGalois.Fam
