import GaussianModel.SteinbergRankThree.Generation.PeakSections.BumpSection
import GaussianModel.SteinbergRankThree.Generation.PeakSections.PolynomialDivision

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter
open scoped NNReal MatrixGroups

variable [Datum]

def onCluster (n : ℕ) (c : SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ])) (f : Hs × Hs → Cl) (y : Hs × Hs) : Cl :=
  f (c.1 • y.1, c.2 • y.2) / ((y.1.factor c.1.toGL * y.2.factor c.2.toGL) ^ 6 * (decayingWeightFunction y.1 * decayingWeightFunction y.2)) ^ n

namespace Peaks
variable {𝕜 : Coef} {f : Hs × Hs → Cl}

def twist (c : SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ])) (y : Hs × Hs) : Cl := (y.1.factor c.1.toGL * y.2.factor c.2.toGL) ^ 6

@[fun_prop] theorem isFn_onCluster (h : IsFn 𝕜 f) (n c) : IsFn 𝕜 (onCluster n c f) := by
  change IsFn 𝕜 fun y => f (moved c y) / (twist c y * spikeProd y) ^ n
  unfold twist; is_fn

end Peaks
open Peaks

end SteinbergRankThree.CoordinateGeneration
