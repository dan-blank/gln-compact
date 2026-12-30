import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.JInvariant.InvariantsDetermineLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

open WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

def scalePair (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem mem_scalePair (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (scalePair L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [scalePair]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [scalePair]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem g_congr (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.G_congr L L' h 4, IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.G_congr L L' h 6]
  exact ⟨rfl, rfl⟩

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators
