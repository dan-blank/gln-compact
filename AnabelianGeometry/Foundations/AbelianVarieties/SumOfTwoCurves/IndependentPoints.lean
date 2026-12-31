import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.GenericOverAlgebraicExtension
import AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section H

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def IndependentMovedPoints.Fr (C : Cv K Ω) (z w : C.CurvePlace₂) : Prop :=
  Algebra.trdeg (k0 K k Ω) (IntermediateField.extendScalars
    ((le_pointField₄ C (k0 K k Ω) z).trans le_sup_left :
      k0 K k Ω ≤ C.ptF (k0 K k Ω) z ⊔ C.ptF (k0 K k Ω) w)) = 2

end H

def IndependentMovedPoints.O2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
  ∀ n : ℤ, n ≠ 0 → ∀ (P₁ V₁ P₂ V₂ : C.CurvePlace₂), G2 C C (k0 K k Ω) P₁ P₂ →
    n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) → V₁ ≠ P₁ → V₂ ≠ P₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₁ V₂ →
    GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₁ → GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ V₂ →
    C.IsGenericPointOver (k0 K k Ω) V₁ ∧ C.IsGenericPointOver (k0 K k Ω) V₂ ∧ IndependentMovedPoints.Fr k C P₂ V₁ ∧
      IndependentMovedPoints.Fr k C P₂ V₂ ∧ IndependentMovedPoints.Fr k C V₁ V₂

end PadicSections.G.Mv
