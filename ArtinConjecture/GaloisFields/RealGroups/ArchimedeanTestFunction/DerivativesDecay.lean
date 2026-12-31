import ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.FiniteVectorReduction
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def Decay {N : ℕ} (κ : ℕ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
    ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ ≤
      C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))

end ArtinGalois.EllipticWhittakerLocal
