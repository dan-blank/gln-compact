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

end FormsAsCovers.Boundary
