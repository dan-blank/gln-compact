import ForMathlib.LinearAlgebra.MatrixPolynomial
import ForMathlib.Growth.Scale

namespace Matrix

variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}

variable [Fintype ι] [Fintype κ]

theorem norm_dotProduct_le_card_mul {u v : ι → R} (hu : ∀ i, ‖u i‖ ≤ a) (hv : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)

theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) :=
  norm_dotProduct_le_card_mul (R := ℝ) hu hv

end Matrix
