import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.SmallBump
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.FourierExpansion

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.Test Grand.𝔸 Filter Topology Set Support MeasureTheory
open Matrix hiding vec map
variable {P : Type} {n j : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l : Multiset (P → ℝ)} {K : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℝ} {g : Test (Fin n) ℝ}

def cols (Λ : Frame n j) := resMat n (square Λ)ᵀ

@[fun_prop] theorem continuous_cols : Continuous (cols (n := n) (j := j)) := (continuous_resMat n).comp continuous_square.matrix_transpose

variable [Divisors P]

variable (f : Fits S late l K) (cg : HasCompactSupport g) (ind : ∀ x, adelicCoordinates n x ∈ tsupport g → ∀ Λ ∈ K, Indep (Fin.cons x Λ : Frame n (j + 2)))
include f cg ind

variable (M : Measures S late E) (h : Halves S early late) (hw : IsWeight K w) {F : E →ₗ[ℝ] ℝ}
  (rad : IsRadon {Λ : Frame n (j + 2) | Indep Λ ∧ Near late S.Vertical l Λ} (F ∘ₗ M.ν l))
include hw

include rad

include h

end FormsAsCovers.Boundary
