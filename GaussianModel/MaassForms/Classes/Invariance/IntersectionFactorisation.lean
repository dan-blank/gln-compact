import GaussianModel.MaassForms.Classes.Invariance.NumericalRing
import GaussianModel.MaassForms.Classes.Invariance.LinearFunctionals

noncomputable section
namespace Maass.Varieties
open GaussianFoundations Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {ξ η ρ : 𝓕.Cl}
  {c : 𝓕.Chow} {i j : ι} {X : ∀ n, Sys (Ω n)}

variable (𝓕) in
def off (i : ι) : Submodule ℝ 𝓕.Cl := .span ℝ {ξ | Nef ξ ∧ 𝓕.degree i ξ = 0}

variable [Nonempty ι]

theorem num_ruling_sq (i) : 𝓕.num (𝓕.ruling i) ^ 2 = 0 := by
  simpa using (num_eq_iff (c := (𝓕.ruling i : 𝓕.Chow) ^ (2 : ℕ)) (c' := 0)).2 (by simp [inter_ruling_sq])

theorem inter_sum_ruling_pow (s : Finset ι) (a : ι → ℝ) (c : 𝓕.Chow) :
    𝓕.inter (c * (∑ j ∈ s, a j • (𝓕.ruling j : 𝓕.Chow)) ^ s.card) = s.card.factorial * (∏ j ∈ s, a j) * 𝓕.inter (c * ∏ j ∈ s, (𝓕.ruling j : 𝓕.Chow)) := by
  simp [← number_num, Invariance.sum_pow_card, smul_pow, num_ruling_sq, Finset.prod_smul, mul_assoc]

theorem vol_sum_rulings (a : ι → ℝ) : 𝓕.vol (∑ j, a j • 𝓕.ruling j) = ∏ j, a j := by
  have := 𝓕.inter_sum_ruling_pow .univ a 1
  simp [inter_prod_ruling] at this
  simp [vol, this, Nat.factorial_ne_zero]

end Maass.Varieties
