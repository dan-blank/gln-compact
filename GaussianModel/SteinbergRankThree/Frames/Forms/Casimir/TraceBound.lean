import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.MonomialMatrices
import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.IntegralBases

noncomputable section
namespace SteinbergRankThree.Casimir
open Finset Matrix

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {n : ℕ}

def mean (d : ι → ℕ) : ℝ := (∑ j, d j : ℕ) / 3

variable [DecidableEq ι]

variable [Datum]

variable {h : ℝ} (pos : 0 < h) (big : 21 ≤ h ^ 3 * Fintype.card ι) (le : ∀ j, d j ≤ n)
include pos big le

end SteinbergRankThree.Casimir
