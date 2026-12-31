import GaussianModel.SteinbergRankThree.PadicHalfSpace.GraphIdeals
import GaussianModel.SteinbergRankThree.Generation.LeafTests

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Peaks
open Half Filter Finset
open scoped NNReal MatrixGroups Classical

variable [Datum] {𝕜 : Coef}

def spikeProd (y : Hs × Hs) : Cl := decayingWeightFunction y.1 * decayingWeightFunction y.2

@[fun_prop] theorem isFn_spikeProd : IsFn 𝕜 spikeProd := by unfold spikeProd; is_fn
@[fun_prop] theorem isInv_spikeProd : IsInv 𝕜 spikeProd := by unfold spikeProd decayingWeightFunction; is_fn
@[simp] theorem spikeProd_ne_zero (y) : spikeProd y ≠ 0 := by simp [spikeProd]
def size (y : Hs × Hs) : ℝ≥0 := ‖spikeProd y‖₊ / canon₂ y ^ 2

end SteinbergRankThree.CoordinateGeneration.Peaks
