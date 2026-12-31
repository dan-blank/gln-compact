import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.EdgeIdealBounds
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Defs
import GaussianModel.SteinbergRankThree.Picard.Nets.Degrees
import GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing
import GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import GaussianModel.SteinbergRankThree.Surface.Extension.RescaledLimits
import GaussianModel.SteinbergRankThree.Picard.Nets.Limit.ThinLayers
import GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightRelations

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function
open scoped NNReal

namespace Picard

variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] {μ ξ : admissible ι}

def canonicalLineProduct (k : ι → ℕ) : admissible ι := ∑ a, k a • ⟨_, canon_mem a⟩

theorem coe_canons (k : ι → ℕ) : (canonicalLineProduct k).1 = ∑ a, k a • Line.canon a := by simp [canonicalLineProduct]

@[simp] theorem degree_canons (k : ι → ℕ) : degree (canonicalLineProduct k) = k := (has_degree _).unique (congrArg _ (coe_canons k))

def reduced : AddChar (admissible ι) ((ι → G) → (ι → Hs) → ℝ≥0) where
  toFun μ g z := μ.1.ω g z / ∏ a, canon (z a) ^ degree μ a
  map_zero_eq_one' := by ext : 2; simp
  map_add_eq_mul' _ _ := by ext : 2; simp [pow_add, Finset.prod_mul_distrib, div_mul_div_comm]

@[simp] theorem reduced_canonicalLineProduct (k : ι → ℕ) : reduced (canonicalLineProduct k) = 1 := funext₂ fun _ _ =>
  (div_eq_one_iff_eq (Finset.prod_pos fun _ _ => by simp).ne').2 (by simp [coe_canons])

variable [DecidableEq ι] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I J : (ι → G) → (ι → Hs) → ℝ≥0} (T : DisjointFramings K ι) {x y t u : ℝ}

end Picard
end SteinbergRankThree
