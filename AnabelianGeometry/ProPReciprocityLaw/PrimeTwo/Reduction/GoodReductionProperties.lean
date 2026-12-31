import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.Defs
import AnabelianGeometry.ProPReciprocityLaw.Reduction.PartSteps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix Family Motives Reduction.Fock

section
variable {K : Type} [NormedField K] (ι : ℂ →+* K)

def ThetaIsBounded : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω →
    0 < thetaSup ι Ω ∧ (∀ x, thetaAbs ι Ω x ≤ thetaSup ι Ω) ∧
      ∃ n : Fin (g + g) → ℤ, thetaAbs ι Ω ((6⁻¹ : ℚ) • (Int.cast ∘ n)) = thetaSup ι Ω

def GoodReductionTestOnNineTorsion₂ : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω →
    (∀ x y : Fin (g + g) → ℤ, ∃ n : Fin (g + g) → ℤ, thetaAbs ι Ω ((9⁻¹ : ℚ) • (Int.cast ∘ y)) ≤
      thetaAbs ι Ω ((9⁻¹ : ℚ) • (Int.cast ∘ x) + (3⁻¹ : ℚ) • (Int.cast ∘ n))) → GoodReduction ι Ω

def GoodReductionOfConjugate : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ) (σ : ℂ ≃+* ℂ), IsPeriodMatrix Ω → IsPeriodMatrix Ω' →
    (∀ z, ‖ι (σ z)‖ = ‖ι z‖) → IsConjugate σ Ω Ω' → (GoodReduction ι Ω ↔ GoodReduction ι Ω')

end

def PartsHaveGoodReduction : Prop :=
  ∀ (ι : ℂ ≃+* ℂ_[2]) (j : PadicAlgCl 2 →+* ℂ) (S : Set (PadicAlgCl 2))
    (V : Type) [AddCommGroup V] [Module (PadicAlgCl 2) V]
    (R : (PadicAlgCl 2 ≃+* PadicAlgCl 2) → Module.End (PadicAlgCl 2) V) (A : Part j S R),
    (∀ c, ι (j c) = (c : ℂ_[2])) → 1 < Module.finrank (PadicAlgCl 2) V →
    (∀ s ∈ localGalois 2, Submodule.span (PadicAlgCl 2) (R '' s) = ⊤) →
    GoodReduction ι.toRingHom A.Ω

end MainClauses.AnabelianReciprocity.ProP.Two
