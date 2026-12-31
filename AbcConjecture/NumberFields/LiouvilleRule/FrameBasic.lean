import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.Foundations.WittJets.LiouvillePoints.BlockFrames.Basic

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem j_lt (hd : ∀ l, dep l ≤ n) (β : Blk dep) : Blk.j β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end AbcNumberFields.G
