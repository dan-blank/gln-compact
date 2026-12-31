import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length

namespace FormsAsCovers.Infinity.True.Single

open Finset Filter Topology Real
open Newton (tw)
open FormsAsCovers.Infinity.Norm (Size)
open scoped ContDiff

variable {ι : Type} [Fintype ι] {δ B : ℝ} {node : ι → ℝ} {κ : ι → ℝ → ℝ}

variable {n d : ℕ} {S : Set (Idx n → ℂ)}

def corner (node : ι → ℝ) (i : ι × ι) : ℂ := ⟨node i.1, node i.2⟩

end FormsAsCovers.Infinity.True.Single
