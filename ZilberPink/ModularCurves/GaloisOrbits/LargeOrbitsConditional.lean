import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.StabiliserLargeOrbit

noncomputable section

def kk (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

def kap (B : ℕ) : ℕ := (B + 4) * (IsogenyEstimate.k1 + 2) * 360

def c1 (A : ℝ) (B : ℕ) : ℝ := 6 * IsogenyEstimate.isogenyEstimateConstant ^ 2 * (360 * kk A B 6 ^ (IsogenyEstimate.k1 + 2)) ^ 360

end

end ZilberPinkModularCurves.G.StabiliserLargeOrbit
