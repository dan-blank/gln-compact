import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative Finset

theorem isLocallyConstant_toZModPow₂ {p : ℕ} [hp : Fact p.Prime] (N : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) N) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  filter_upwards [Metric.closedBall_mem_nhds y (zpow_pos (show (0 : ℝ) < p by exact_mod_cast hp.out.pos) (-N : ℤ))] with z hz
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rwa [Metric.mem_closedBall, dist_eq_norm] at hz

end ProPGrothendieck.IR.J2
