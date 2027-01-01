import GaussianModel.MaassForms.HardSubspace.Permutations.SortedFlagStacks
import GaussianModel.MaassForms.HardSubspace.Permutations.GaussianMeanWidth

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois Finset Function
open scoped BigOperators
variable {K : Lin} [Tensor K] {α β κ ι I : Type*} [Fintype α] [Fintype κ] [Fintype ι] [Fintype I] [DecidableEq I] {h : ℕ} [NeZero h]

def selected (ω : I → Fin h) : Finset I := {i | ω i = 0}

theorem expect_selected {φ d : Finset I → I → ℝ} (p : ∀ S i, 0 ≤ d S i) (l : ∀ S i, φ (S.erase i) i ≤ φ S i + d S i) :
    (𝔼 ω : I → Fin h, ∑ i, φ (selected ω) i) / h ≤ 𝔼 ω : I → Fin h, ∑ i ∈ selected ω, (φ (selected ω) i + d (selected ω) i) := by
  conv_rhs => enter [2, ω]; rw [selected, sum_filter, ← selected]
  rw [expect_sum_comm, expect_sum_comm, sum_div]; refine sum_le_sum fun i _ => ?_
  have e (g : (I → Fin h) → ℝ) : 𝔼 ω, g ω = 𝔼 ω, 𝔼 j, g (update ω i j) := by
    have : Involutive fun p : (I → Fin h) × Fin h => (update p.1 i p.2, p.1 i) := fun p => by simp
    have := Fintype.expect_bijective _ this.bijective _ (g ·.1) fun _ => rfl
    simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using this.symm
  rw [expect_div]; conv_rhs => rw [e]
  refine expect_le_expect fun ω _ => ?_
  simp only [update_self, Fintype.expect_eq_sum_div_card, sum_ite_eq', mem_univ, ite_true, Fintype.card_fin]; gcongr
  by_cases z : ω i = 0
  · rw [← z, update_eq_self]; linarith [p (selected ω) i]
  · convert l _ i; ext j; by_cases n : j = i <;> simp [selected, n, z]

end Maass.HardSubspace₂.Permutations
