import ArtinConjecture.GaloisFields.Statements.FiniteModel.MatrixComplexes
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000 in
def ImageRingIsIntegral : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) ∧ (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) ∧
    ∃ I : ℕ → Ideal (chS f).range, (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) ∧
      (∀ m, Finite ((chS f).range ⧸ I m)) ∧
      (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m)

end ArtinGalois.Fam
