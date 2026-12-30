import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import ZilberPink.ModularCurves.GaloisOrbits.Stabiliser
import ZilberPink.ModularCurves.GaloisOrbits.StableCyclicSubgroup
import ZilberPink.ModularCurves.GaloisOrbits.LegendreParameter

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.LegendreParameterAndFactorials

noncomputable section

theorem Kc_cast_mono {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (IsogenyEstimate.IsogenyBoundConstant A B m : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B n : ℝ) := by
  unfold IsogenyEstimate.IsogenyBoundConstant
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

end

end ZilberPinkModularCurves.G.LegendreParameterAndFactorials
