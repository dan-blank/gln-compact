import GaussianModel.SteinbergRankThree.Frobenius.Lattices.Parabolic

namespace SteinbergRankThree.Frobenius.Unif
open Topology

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p}

theorem iwasawa (g : ϖ.group) : ∃ s : ϖ.group, s.1 0 1 = 0 ∧ s.1 0 2 = 0 ∧ ∃ k ∈ ϖ.K, g = s * k := by
  obtain ⟨k, m, c, e⟩ : ∃ k ∈ ϖ.K, ∃ c, ∀ j, g.1.1 0 j = c * k.1.1 0 j := by
    by_cases n : InBall g
    · have o := (norm_nonneg _).trans_lt n.1
      exact ⟨ϖ.point (g.1.1 0 1 / g.1.1 0 0) (g.1.1 0 2 / g.1.1 0 0), by simp [point, special_mem, Fin.forall_fin_succ, div_le_one o, n.1.le, n.2.le],
        g.1.1 0 0, by simp [point, Fin.forall_fin_succ, mul_div_cancel₀ _ (norm_pos_iff.1 o)]⟩
    obtain ⟨o, a, b⟩ | ⟨o, a, b⟩ := of_not_inBall n
    on_goal 1 => refine ⟨ϖ.special !![g.1.1 0 0 / g.1.1 0 1, 1, g.1.1 0 2 / g.1.1 0 1; -1, 0, 0; 0, 0, 1], ?_, g.1.1 0 1, ?_⟩
    on_goal 3 => refine ⟨ϖ.special !![g.1.1 0 0 / g.1.1 0 2, g.1.1 0 1 / g.1.1 0 2, 1; 1, 0, 0; 0, 1, 0], ?_, g.1.1 0 2, ?_⟩
    all_goals simp [special_mem, Fin.forall_fin_succ, div_le_one (norm_pos_iff.2 o), a, b, mul_div_cancel₀ _ o]
  have r j : (g * k⁻¹).1.1 0 j = c * (1 : Matrix (Fin 3) (Fin 3) ℚ_[p]) 0 j := by
    rw [← k.1.mul_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mul_apply, e, Finset.mul_sum, mul_assoc]
  exact ⟨g * k⁻¹, (r 1).trans (by simp), (r 2).trans (by simp), k, m, by simp⟩

theorem IsWeight.sub {v w : ϖ.group → ℝ} (a : IsWeight v) (b : IsWeight w) : IsWeight fun g => v g - w g := by
  obtain ⟨O, o, f⟩ := a.smooth
  obtain ⟨O', o', f'⟩ := b.smooth
  exact ⟨fun s g i j => by rw [a.left s g i j, b.left s g i j, mul_sub], O ⊓ O', o.inter o', fun g k m => by simp only [f g k m.1, f' g k m.2]⟩

end SteinbergRankThree.Frobenius.Unif

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

theorem embAt_comp {ι : Type} [Finite ι] (g h) (A : 𝓕.Fn.Sub ι) : η.embAt (g * h) A = η.embAt g (𝓕.act (x.pair h)⁻¹ A) := by
  simp only [embAt_apply, map_mul, mul_inv_rev, Action.mul_apply]

end
end SteinbergRankThree.Frobenius.Valuation
