import GaussianModel.SteinbergRankThree.Descent.Walls.Wall
import GaussianModel.SteinbergRankThree.Descent.Walls.Graded.Staircase

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Pieces Walls Finset Filter Topology

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

structure Core (N : (Fun F.k).Sub Unit) (Z A B : (Fun K.k).Sub Unit) (μ C η : ℝ) : Prop where
  const : F.S.V.const N
  field : K.S.V.field Z
  le : Z ≤ A
  layer : Layer K.S A B μ
  top : Gentle K.S B C
  share : (1 - η) * exc N (Fun.map e.emb Z) ≤ exc N (Fun.map e.emb A) - exc N (Fun.map e.emb B)

variable {e} {N : (Fun F.k).Sub Unit} {A B Z : (Fun K.k).Sub Unit} {μ c C η δ : ℝ}

theorem Core.mono {μ' C' η'} (h : Core e N Z A B μ C η) (a : μ ≤ μ') (b : C ≤ C') (c : η ≤ η') : Core e N Z A B μ' C' η' :=
  { h with layer := h.layer.mono a, top := h.top.mono b, share := le_trans (by gcongr; exact exc_nonneg ..) h.share }

end SteinbergRankThree.Descent.Graded
