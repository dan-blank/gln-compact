import ForMathlib.NumberTheory.SphericalFunctions.Symmetrize

open Finset MvPolynomial

noncomputable section

namespace Science.SphericalFunctions

variable {A : Type*} [CommRing A] {n m : ℕ}

theorem IsGradedSeries.one {σ : Type*} (w : σ → ℕ) :
    IsGradedSeries w (1 : PowerSeries (MvPolynomial σ A)) := fun d => by
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · exact h ▸ isWeightedHomogeneous_one A w
  · exact isWeightedHomogeneous_zero A w d

theorem IsGradedSeries.mul {σ : Type*} {w : σ → ℕ} {F G : PowerSeries (MvPolynomial σ A)}
    (hF : IsGradedSeries w F) (hG : IsGradedSeries w G) : IsGradedSeries w (F * G) := fun d => by
  rw [PowerSeries.coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ _ fun p hp =>
    mem_antidiagonal.1 hp ▸ (hF p.1).mul (hG p.2)

end Science.SphericalFunctions
