import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SumOfTwoCurvesDifferenceCase.Main : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ P₂ V₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) → V₁ ≠ P₁ → V₂ ≠ P₂ → False

end PadicSections.G.Mv
