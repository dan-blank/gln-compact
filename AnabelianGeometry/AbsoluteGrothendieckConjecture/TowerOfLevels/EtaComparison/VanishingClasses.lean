import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.FormsAtHigherLevel

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem exists_pow_small₂ (C d : ℝ) (hd : 0 < d) (i : ℕ) : ∃ k : ℕ, C * (p : ℝ) ^ (-((i + k : ℕ) : ℝ)) < d := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : Tendsto (fun n : ℕ => C * ((p : ℝ)⁻¹) ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hp)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hd))
  refine ⟨N, ?_⟩
  have := hN (i + N) (by omega)
  rwa [Real.rpow_neg (by linarith), Real.rpow_natCast, ← inv_pow]

theorem gaussField_frm_add {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (u v : Fin h → G.CC) :
    G.frm c (fun r => u r + v r) = G.frm c u + G.frm c v := by
  simp only [GaussField₂.frm, mul_add, Finset.sum_add_distrib]

end
end AbsoluteGrothendieck.LevelTower.Pp
