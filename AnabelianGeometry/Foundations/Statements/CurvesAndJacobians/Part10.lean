import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TensorFunctionFields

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

def PlaceSpecializesTo (C : Cv K Ω) (L0 : IntermediateField K Ω) (s : Sp Ω) (P V : C.CurvePlace₂) : Prop :=
  ∀ f ∈ C.FunctionSubfieldOver L0, f ∈ V.1 → s.SpecializesTo₂ (C.vl P f) (C.vl V f)

def IsEtaleParameter (C : Cv K Ω) (L0 : IntermediateField K Ω) (V : C.CurvePlace₂) (τ : C.F) : Prop :=
  τ ∈ C.FunctionSubfieldOver L0 ∧ τ ∈ V.1 ∧ B.IsUnif V (τ - algebraMap Ω C.F (C.vl V τ))

namespace Sf

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

def X : Type := {x : ZarhinThetaJacobians.ThetaQuotientGroup T // S.m • x = S.π₁ S.P₁ + S.π₂ S.P₂}

def rep (x : S.X) : T.M := Quotient.out x.1

def E₀ (L0 : IntermediateField K Ω) : IntermediateField K Ω := C₁.ptF L0 S.P₁ ⊔ C₂.ptF L0 S.P₂

def E (L0 : IntermediateField K Ω) (x : S.X) : IntermediateField K Ω := S.E₀ L0 ⊔ T.fl (S.rep x)

def t₁ : Ω := C₁.vl S.P₁ S.Δ₁.t₀

def t₂ : Ω := C₂.vl S.P₂ S.Δ₂.t₀

def C (p : ℕ) (L0 : IntermediateField K Ω) (γ γ' : S.X → Ω) : Prop :=
  ∀ x, ∃ a : ℕ → ℕ → Ω, (∀ i j, a i j ∈ S.E L0 x) ∧
    γ x = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j ∧
    γ' x = a (p - 1) (p - 1)

end Sf

end W

section M

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def Sf.IsAdmissible₂ (p : ℕ) {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) : Prop :=
  C₁.IsCurveModel ∧ C₂.IsCurveModel ∧ Mor k C₁ T S.π₁ ∧ Mor k C₂ T S.π₂ ∧ ¬ p ∣ S.m ∧ G2 C₁ C₂ (k0 K k Ω) S.P₁ S.P₂ ∧
    T.IsFixedOverSubfield (k0 K k Ω) S.b₀ ∧ ∀ x : S.X, T.ϑ (S.rep x + S.b₀) ≠ 0

end M


end PadicSections.G.Mv
