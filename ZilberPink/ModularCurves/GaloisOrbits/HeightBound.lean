import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Rationality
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

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators
