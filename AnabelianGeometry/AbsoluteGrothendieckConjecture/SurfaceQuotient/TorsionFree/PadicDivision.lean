import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuous_padicInt_toZMod : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  have hlc : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, fun y hy => ?_⟩
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  exact hlc.continuous

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
