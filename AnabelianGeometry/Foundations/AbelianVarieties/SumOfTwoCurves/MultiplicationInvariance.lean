import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.IndependentPoints

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LogDerivSpanMulInvariance.Hyp : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ H : Submodule Ω C.F, H ≤ Sl p Δ T π →
    (H = Sl p Δ T π ∨ Module.finrank Ω H + 1 = Module.finrank Ω (Sl p Δ T π)) →
    (∀ u ∈ H, ∀ u' ∈ H, u * Δ.dr u' = u' * Δ.dr u) → False

end PadicSections.G.Mv
