import GaussianModel.RankTwo.Automorphic.StandardLFunction.DifferenceEquationFactor
import GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts

noncomputable section
namespace Automorphic.Standard
open Complex Set Filter Topology NumberField Twists
open scoped Real
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {b : Ideal (𝓞 F) → ℂ} {L : ℂ → ℂ}

theorem norm_div_le (z : ℂ) (n : ℕ) {σ : ℝ} {s : ℂ} (p : 0 < σ) (l : σ ≤ s.re) : ‖z / n ^ s‖ ≤ ‖z / n ^ (σ : ℂ)‖ := by
  rw [norm_div, norm_div, norm_natCast_cpow_of_re_ne_zero _ (p.trans_le l).ne', norm_natCast_cpow_of_re_ne_zero _ (mod_cast p.ne')]
  obtain rfl | n := n.eq_zero_or_pos
  · simp [p.ne', (p.trans_le l).ne']
  gcongr _ / ?_; exact Real.rpow_le_rpow_of_exponent_le (mod_cast n) l

theorem exists_far (h : Sums b L) (top : b ⊤ = 1) : ∃ σ, ∀ s : ℂ, σ ≤ s.re → 1 / 2 ≤ ‖L s‖ := by
  classical
  have two := (eventually_ge_atTop (2 : ℝ)).comap re
  have := tendsto_tsum_of_dominated_convergence (f := fun s 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s) (g := fun 𝔫 => if 𝔫 = ⊤ then 1 else 0) (h (2 : ℝ) (by simp)).summable.norm
    (fun 𝔫 => ?_) (two.mono fun s l _ => norm_div_le _ _ two_pos l)
  · obtain ⟨σ, e⟩ := eventually_atTop.1 (eventually_comap.1 (two.and (this.norm.eventually_const_le (u := 1 / 2) (by norm_num))))
    exact ⟨σ, fun s l => (h s (one_lt_two.trans_le (e _ l s rfl).1)).tsum_eq ▸ (e _ l s rfl).2⟩
  split_ifs with e
  · simp [e, top, tendsto_const_nhds]
  obtain z | l := lt_or_gt_of_ne (mt Ideal.absNorm_eq_one_iff.1 e)
  · exact tendsto_const_nhds.congr' (two.mono fun s l => by simp [Nat.lt_one_iff.1 z, ne_zero_of_re_pos (two_pos.trans_le l)])
  simp only [tendsto_zero_iff_norm_tendsto_zero (E := ℂ), norm_div, norm_natCast_cpow_of_pos l.pos]
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop_of_base_gt_one _ (mod_cast l)).comp tendsto_comap)

end Automorphic.Standard
