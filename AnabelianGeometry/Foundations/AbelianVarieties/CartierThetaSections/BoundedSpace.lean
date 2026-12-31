import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace BoundedSpace₂

def Bd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p → 2 ≤ S.m →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
      ∃ N : Submodule (k0 K k Ω) (S.X → Ω), S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U 1 N ∧ Module.Finite (k0 K k Ω) N ∧
        Module.finrank (k0 K k Ω) N ≤ Module.finrank Ω (U a D) * (S.m ^ 2 + c) ^ h

end BoundedSpace₂

end PadicSections.G.Mv
