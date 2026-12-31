import GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.DiagonalWeight
import GaussianModel.SteinbergRankThree.Generation.LeafTests

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter
open Submodule (span)
open scoped NNReal MatrixGroups Classical

variable [Datum]

namespace Peaks
variable {𝕜 : Coef} {R d k : ℕ} {p : Hs × Hs → Cl}

def moved (c : SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ])) (y : Hs × Hs) : Hs × Hs := (c.1 • y.1, c.2 • y.2)

@[fun_prop] theorem isFn_moved (c) : IsFn 𝕜 (moved c) := by unfold moved; is_fn
@[simp] theorem moved_one (y) : moved 1 y = y := by simp [moved]
end Peaks
end SteinbergRankThree.CoordinateGeneration
