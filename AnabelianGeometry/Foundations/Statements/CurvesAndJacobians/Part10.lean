import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

structure Sf (T : ThetaVarietyData K Ω) (C₁ C₂ : Cv K Ω) where
  Δ₁ : CoordinateDerivation₂ C₁
  Δ₂ : CoordinateDerivation₂ C₂
  π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T
  π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T
  m : ℕ
  P₁ : C₁.CurvePlace₂
  P₂ : C₂.CurvePlace₂
  b₀ : T.M

namespace Sf

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

def X : Type := {x : ZarhinThetaJacobians.ThetaQuotientGroup T // S.m • x = S.π₁ S.P₁ + S.π₂ S.P₂}

def rep (x : S.X) : T.M := Quotient.out x.1

def E₀ (L0 : IntermediateField K Ω) : IntermediateField K Ω := C₁.ptF L0 S.P₁ ⊔ C₂.ptF L0 S.P₂

def E (L0 : IntermediateField K Ω) (x : S.X) : IntermediateField K Ω := S.E₀ L0 ⊔ T.fl (S.rep x)

end Sf

end W

end PadicSections.G.Mv
