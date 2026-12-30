import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Rationality
import ZilberPink.ModularCurves.GaloisOrbits.OrbitBoundConditional
import ZilberPink.ModularCurves.GaloisOrbits.LogLiouvilleInequality
import ZilberPink.ModularCurves.GaloisOrbits.Stabiliser
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

open WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

theorem lat_of (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) (l : ℂ) (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (hjl : (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ = modularJComplex₂ τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic (scalePair (PeriodPairOneTau τ hτ) s hs) (IsogenyEstimate.a2 l) = IsogenyEstimate.f l := by
  obtain ⟨L0, -, hcub0⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds l hl0 hl1
  obtain ⟨hJ1, hJ2, hJ3⟩ := ZilberPinkModularCurves.J.J3_holds.2.1
  have hjLt : ZilberPinkModularCurves.P.latticeJInvariant (PeriodPairOneTau τ hτ) = ZilberPinkModularCurves.P.latticeJInvariant L0 := by
    rw [hJ2 L0 l hcub0, hjl, hJ1 (PeriodPairOneTau τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show modularJComplex₂ (τ / 1) = modularJComplex₂ τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := hJ3 _ _ hjLt
  refine ⟨s, hs, ?_⟩
  have hLL0 : (scalePair (PeriodPairOneTau τ hτ) s hs).lattice = L0.lattice := by
    ext z
    rw [mem_scalePair]
    constructor
    · intro h
      have : z ∈ (L0.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (L0.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (PeriodPairOneTau τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, e3⟩ := g_congr _ L0 hLL0
  unfold IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic
  rw [e2, e3]
  exact hcub0

theorem log_branch (X y C1 P Z C : ℝ) (hy : 0 < y) (hXy : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (hPZ : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (hC1 : 1 ≤ C)
    (hlog : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht4 : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have ht2 : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination ht4 + hXy
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have hmain : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [ht2]
    linarith
  have htZ : t ≤ Z := by
    by_contra h
    push Not at h
    have ht1 : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right hPZ ht0
    have e3 : C ≤ C * t := le_mul_of_one_le_right (by linarith) ht1
    have e4 : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← ht4]
  exact pow_le_pow_left₀ ht0 htZ 4

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators
