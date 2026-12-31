import ArtinConjecture.GaloisFields.Statements.LevelComparison.Complexes
import ArtinConjecture.GaloisFields.Statements.CochainOperators.PositiveMonoid
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B}
def IsOpenLevelIdeal (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : Prop :=
  (∃ k, (B.p : LevelWeightDiamondAlgebra D c n) ^ k ∈ 𝔞) ∧ ∃ k, (RingHom.ker (levelAlgebraAugmentation D c n)) ^ k ≤ 𝔞
def Cx.opA {H : Type} (C : Cx D c H) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (t : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (ht : IsChain (C.d n) t) : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞) :=
  toCCHom _ _ _ (fun j => (t j).map (Ideal.Quotient.mk 𝔞)) (by intro j; have := ht j; simp only [← Matrix.map_mul, this])
end ArtinGalois.Fam
