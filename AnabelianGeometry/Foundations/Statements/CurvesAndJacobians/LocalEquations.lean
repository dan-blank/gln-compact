import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def IsLocalEquationFamilyOver (C : Cv K Ω) (L : IntermediateField K Ω) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) : Prop :=
  ∀ V : C.CurvePlace₂, γ V ∈ C.FunctionSubfieldOver L ∧ ∀ τ : C.F, B.IsUnif V τ → V.1.valuation (γ V) = V.1.valuation τ ^ (X V)

namespace CoordinateDerivation₂

variable {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

def av (δ : C.F → C.F) (x : C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F) (h : C.F) : Ω :=
  ∑ V ∈ X.support, Δ.rs V ((δ (γ V) - Finsupp.single C.inf x V * Δ.dr (γ V)) / γ V * h)

end CoordinateDerivation₂

section R

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def PhR (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (_Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (X : C.Dv)
    (ξ : C.CurvePlace₂ →₀ C.F) (ζ : C'.CurvePlace₂ →₀ C'.F) : Prop :=
  (∀ U : C'.CurvePlace₂, ζ U ∈ C'.FunctionSubfieldOver (k0 K k Ω)) ∧ (∀ U ∈ ζ.support, C'.IsRationalPointOver (k0 K k Ω) U) ∧
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (u' : ValuationSubring C'.F) (rd' : u' →+* C'.F) (rp' : C'.CurvePlace₂ → C'.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → C'.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp' →
    ∀ (f : C.F) (Df Y' : C.Dv), f ≠ 0 → B.IsDivOf Ω C.F f Df →
      (∀ x ∈ (X + Df - p • Y').support, rp x ∉ ξ.support) →
      Δ.pr ξ (Δ.dl f) - C'.vl P (ζ (rp' P)) ∈ s.w

end R

end PadicSections.G.Mv
