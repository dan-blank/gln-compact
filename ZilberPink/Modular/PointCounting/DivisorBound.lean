import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Tower.Defs
import ZilberPink.Modular.Tower.Statement
import ZilberPink.Modular.ConvergentSeries.Statement
import ZilberPink.Modular.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.GL.G1Fixed

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.GL

theorem det_le {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

end

end ZilberPinkModular.GL.G1Fixed
