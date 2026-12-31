import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.NormIndependence

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Scales
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)

variable {P : Type} [Divisors P] {d e : ℕ} [NeZero d] {b : Band P} {Φ O : P → ℝ} {U : (convex P).Convex} {L c : ℝ}

theorem eventually_beats {r : ℝ} (pos : 0 < r) (a c : ℝ) : ∀ᶠ j : ℕ in atTop, (a * j + c) * exp (-r * j) ≤ 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r pos).const_mul a).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 r pos).const_mul c)).eventually_le_const (u := 1) (by simp))] with j l
  simpa [add_mul, mul_assoc] using l

end FormsAsCovers.Summit.Far.Long
