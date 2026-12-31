import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem isLocallyConstant_fun_toZModPow (n : ℕ) : IsLocallyConstant (fun z : ℤ_[p] => PadicInt.toZModPow n z) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [Metric.isOpen_iff]
  intro z hz
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos hp0 _, fun w hw => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
  have hw' : ‖w - z‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (w - z) n).1 hw'
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at this
  rw [this, hz]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
