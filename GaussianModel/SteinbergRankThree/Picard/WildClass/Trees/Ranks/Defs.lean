import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights
import GaussianModel.SteinbergRankThree.Lamination.FrameRank.FundamentalDomain

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Finset

structure Rooted (ι : Type) where
  root : ι
  up : ι → ι
  depth : ι → ℕ
  depth_lt {b} : b ≠ root → depth (up b) < depth b

namespace Rooted

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Rooted ι)

def edges : Finset ι := univ.erase F.root

@[simp] theorem mem_edges {b} : b ∈ F.edges ↔ b ≠ F.root := by simp [edges]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K (ι → Hs) (ι → Γ) (ι → G)) (ψ : ι → Gt → ℝ)

def ideal (S : Finset ι) (w : ι → ℝ) : L.Sub :=
  L.T (.pi fun b => canonical (w b)) ((piWeight fun b => metric (w b)) * ∏ b ∈ S, graphWeight (F.up b) b (ψ b))

def rank (w : ι → ℝ) : ℝ := realModuleDim₂ (L.sections (.pi fun b => canonical (w b))) - realModuleDim₂ (⨆ b ∈ F.edges, F.ideal L ψ {b} w)

end Rooted

end SteinbergRankThree.Lam
