import GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightLines
import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines
import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Powers

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Half Lam Set Filter
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {μ ν : PiLine ι}

@[simps] def ofNef {μ : Bundles.Line (ι → Hs) (ι → Γ) (ι → G)} (h : μ.Nef) : PiLine ι where
  __ := μ
  ω g z := (ℓ : ℝ≥0) ^ μ.log g z
  factor_mul := μ.mul
  keeps γ g z := by rw [← μ.keeps γ g z, NNReal.rpow_add ell_pos.ne', Bundles.rpow_logNorm (by simp)]
  step R := (μ.step R).map fun f z => (ℓ : ℝ≥0) ^ f z
  nef g := by obtain ⟨W, rfl⟩ := h; exact (W.nef g).semiample

end SteinbergRankThree.Picard.Relations
