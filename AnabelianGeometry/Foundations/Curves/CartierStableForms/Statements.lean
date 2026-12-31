import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ThetaPullbackAlongNeg : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), HasThetaPullbackDatum C T π a D → HasThetaPullbackDatum C T (-π) a (-D)

end PadicSections.G.Mv
