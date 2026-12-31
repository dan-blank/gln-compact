import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical

theorem toZMod_eq_zero_iff_norm_lt_one₄ {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem isLocallyConstant_padicInt_toZMod {p : ℕ} [Fact p.Prime] : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y h
  rw [← sub_eq_zero, ← map_sub, toZMod_eq_zero_iff_norm_lt_one₄]
  simpa [dist_eq_norm] using h

end ProPGrothendieck.AbsoluteGenusZero
