import GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws
import GaussianModel.SteinbergRankThree.Adic.RankBetweenIdempotents

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Topology Matrix
open Fintype (card)
open Maass.Adic (Bounded)
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {ι κ μ ν : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  {a b : ∀ i, Matrix (ι i) (κ i) Cl} {r : ℝ}

theorem ordRank_le_one (a : ∀ i, Matrix (ι i) (κ i) Cl) : ordRank a ≤ 1 := sub_le_self _ (Adic.share_nonneg _)

theorem ordRank_mono {b : ∀ i, Matrix (μ i) (κ i) Cl} (h : ∀ x, Adic.Moderate x → Adic.Kills b x → Adic.Kills a x) : ordRank a ≤ ordRank b := sub_le_sub_left (Adic.share_mono h) 1

@[simp] theorem ordRank_one [∀ i, DecidableEq (ι i)] : (ordRank fun i => (1 : Matrix (ι i) (ι i) Cl)) = 1 := by
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (ι i); · simp [ordRank_of_empty n]
  exact (ordRank_le_one _).antisymm (le_ordRank_of_inverse n .one (by simp) fun s l => .of_forall fun i => by grw [l]; simp)

@[simp] theorem ordRank_neg : (ordRank fun i => -a i) = ordRank a := 
  le_antisymm (ordRank_mono fun x _ k => (Adic.Null.neg k).congr (by simp [neg_mulVec])) (ordRank_mono fun x _ k => (Adic.Null.neg k).congr (by simp [neg_mulVec]))

variable {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] [∀ i, DecidableEq (ι i)] {a : ∀ i, Matrix (ι i) (ι i) Cl}

end SteinbergRankThree
