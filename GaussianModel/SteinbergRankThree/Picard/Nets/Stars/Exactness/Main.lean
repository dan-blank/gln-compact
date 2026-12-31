import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.ForestKoszulComplex
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.RootExistence

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

variable (K) in
structure Bough (J : ℕ) where
  root : Frame K 𝔾 Lam.Point
  leaf : Fin J → FrameChainWithNet K
  α : Fin J → Profile 𝔾
  root_mem : root ∈ frames K
  apart (j) : Disjoint root.sites (leaf j).sites
  disjoint : Pairwise fun i j => Disjoint (leaf i).sites (leaf j).sites

namespace Bough

section

variable {J : ℕ} (b : Bough K J) (k : Fin J → ℕ)

def sites : Set Site := b.root.sites ∪ ⋃ j, (b.leaf j).sites

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → ℕ} (R : Roots K ι) (W : ι → ℝ) (β : Profile 𝔾) (b : ∀ i, Bough K (J i)) (k : ∀ i, Fin (J i) → ℕ)

structure Suits : Prop where
  apart (i j) : Disjoint (R.sites i) (b j).sites
  disjoint : Pairwise fun i j => Disjoint (b i).sites (b j).sites
  sparse_root : Sparse graphSpread (support β.star)
  sparse (i j) : Sparse graphSpread (support ((b i).α j))
  spare (i) : graphCostWidth * β.peak < W i
  root (i) : rate * (graphCostWidth * (β.peak + ∑ j, ((b i).α j).peak)) < (b i).root.width
  wide (i j) : rate * (graphCostWidth * ((b i).α j).peak) < (((b i).leaf j).frame 0).width

variable (J) in
abbrev Node : Type := ι ⊕ Σ i, Fin (J i)

@[simps] def hanging : Hanging ι (Node J) where
  up := Sum.map id (.inl ·.1)
  depth := Sum.elim 0 1
  depth_lt := by rintro (_ | _) (_ | _) <;> simp
  α := Sum.elim (fun _ => β.star) fun x => (b x.1).α x.2

variable {R W β b k} (s : Suits R W β b) {w : ℝ} {μ ν : PiLine ι}
include s

variable [Nonempty ι] (l : ∀ i j, k i j + netSize σ ≤ ((b i).leaf j).length)
include l

end Bough

end SteinbergRankThree.Picard
