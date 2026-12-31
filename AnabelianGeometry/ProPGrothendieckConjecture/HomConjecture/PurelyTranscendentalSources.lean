import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
open IntermediateField
variable {K Θ Ω : Type} [Field K] [Field Θ] [Field Ω] [Algebra K Θ] [Algebra K Ω] [Algebra Θ Ω] [IsScalarTower K Θ Ω] [IsAlgClosed Θ]
theorem mvX (Θ : Type) [Field Θ] (n : ℕ) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Θ Ω) (t : Fin n → Ω), IsAlgClosed Ω ∧ IsTranscendenceBasis Θ t :=
  ⟨AlgebraicClosure (FractionRing (MvPolynomial (Fin n) Θ)), _, _, _, inferInstance,
    have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin n) Θ)) (nonZeroDivisors (MvPolynomial (Fin n) Θ))
    ((IsTranscendenceBasis.mvPolynomial (Fin n) Θ).algebraMap_comp (A := FractionRing (MvPolynomial (Fin n) Θ))).algebraMap_comp⟩
end ProPGrothendieck
