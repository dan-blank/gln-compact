import AbcConjecture.NumberFields.LiouvilleRule.FrameBasic
import AbcConjecture.Foundations.WittJets.LiouvillePoints.Frame

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets.BlockFrames (tendsto_posLog_div tendsto_posLog_const_div mul_exp_logScaleSq_le isSize_logScaleSq isSize_mul_J
  negl_pair_smul_prod_of_config small_smul)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def frameSizes (R : Regime) (τ : ι → ℝ≥0) : BlockVariableName dep → ℕ → ℝ
  | (β, false) => fun i => τ (Blk.l β) * R.J i
  | (_, true) => R.LogScaleSq

variable {dep} {R : Regime} {τ : ι → ℝ≥0} {Z : BlockVariableName dep → IntVariableSeq} {y : ι → IntegerSeq}

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)

variable (dep) in
def framePoint (Z : BlockVariableName dep → IntVariableSeq) (y : ι → IntegerSeq) (s t : Blk dep → ℝ≥0) : W.X := W.K (fr dep y Z) (wt dep s t)

variable (dep) in
def weightPoint (τ : ι → ℝ≥0) (Z : BlockVariableName dep → IntVariableSeq) (y : ι → IntegerSeq) : W.X := framePoint dep W Z y (fun β => τ (Blk.l β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.Config Z (frameSizes dep R τ))
  (hy : Admissible R τ y)
include hn hd hτ h

end AbcNumberFields.G
