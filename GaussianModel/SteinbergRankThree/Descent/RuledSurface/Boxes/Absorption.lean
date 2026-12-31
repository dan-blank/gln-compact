import GaussianModel.SteinbergRankThree.Descent.BaseChange.Defs
import GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology Hulls

variable {G : HaarGroup} (B : Base G) {X : Sys B.Ω} {ε η s w : ℝ}

theorem eventually_le_hull (s0 : 0 < s) (n : 0 < η) (e : 0 < ε) :
    ∀ᶠ m in B.V.pads s, ∀ᶠ q in B.V.pads η, q.2 * s ^ 2 * (1 - ε) ≤ (q.1 * m.1).hull B.V.const (q.2 * s ^ 2) := by
  have a : B.V.IsAdditive := B.v.isAdditive B.v.tower.small
  have := B.V.pads_neBot s0
  obtain ⟨_, h⟩ := (a η n s s0 s s0 1 0 (s ^ 2) (by positivity) (s ^ 2 * ε) (by positivity)).exists
  refine h.mono fun m h => ?_
  filter_upwards [h, B.V.pad_over n] with q h ⟨_, p⟩
  rw [pow_one, pow_zero, mul_one, min_eq_right (by push_cast; nlinarith)] at h
  rw [mul_assoc, ← le_div_iff₀' p]
  linarith [(abs_le.1 h).1]

end SteinbergRankThree.Descent.Base
