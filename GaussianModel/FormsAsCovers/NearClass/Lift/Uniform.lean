import GaussianModel.FormsAsCovers.NearClass.Lift.UniformRanks
import GaussianModel.FormsAsCovers.NearClass.Lift.TowerRegularity

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound RamanujanBound.Axes Grand GaussianFoundations.Laurent Filter Topology Tests
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K : Type} [OpField K] [Algebra ℚ K]

variable (𝔸) in
def standardChargeRe (s : Scale r) [NeZero r] : PolyFun G →ₗ[ℝ] ℝ where
  toFun P := ∑ n, (s.coef n).re * P (n.1 • 𝔸.h)
  map_add' P Q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c P := by simp [Finset.mul_sum, mul_left_comm]

end FormsAsCovers.Near.Lift
