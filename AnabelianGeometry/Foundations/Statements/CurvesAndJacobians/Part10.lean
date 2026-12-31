import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07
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

def IsEquivariantFamily₃ (L0 : IntermediateField K Ω) (γ : S.X → Ω) : Prop :=
  (∀ x, γ x ∈ S.E L0 x) ∧ ∀ (σ : Ω ≃ₐ[K] Ω) (x x' : S.X), (∀ a ∈ S.E₀ L0, σ a = a) →
    x'.1 = ZarhinThetaJacobians.cl T (σ • S.rep x) → γ x' = σ (γ x)

def IsRegularSection (L0 : IntermediateField K Ω) (γ : S.X → Ω) : Prop :=
  ∀ (x : S.X) (s : Sp Ω) (V₁ : C₁.CurvePlace₂) (V₂ : C₂.CurvePlace₂) (τ₁ : C₁.F) (τ₂ : C₂.F), s.IsSpecializationOver L0 →
    T.ϑ (T.red s (S.rep x) + S.b₀) ≠ 0 → PlaceSpecializesTo C₁ L0 s S.P₁ V₁ → PlaceSpecializesTo C₂ L0 s S.P₂ V₂ →
    IsEtaleParameter C₁ L0 V₁ τ₁ → IsEtaleParameter C₂ L0 V₂ τ₂ →
    γ x / (C₁.vl S.P₁ (S.Δ₁.dr τ₁) * C₂.vl S.P₂ (S.Δ₂.dr τ₂)) ∈ s.w

def C (p : ℕ) (L0 : IntermediateField K Ω) (γ γ' : S.X → Ω) : Prop :=
  ∀ x, ∃ a : ℕ → ℕ → Ω, (∀ i j, a i j ∈ S.E L0 x) ∧
    γ x = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j ∧
    γ' x = a (p - 1) (p - 1)

def Onto (p : ℕ) (L0 : IntermediateField K Ω) (N N' : Submodule L0 (S.X → Ω)) : Prop :=
  (∀ γ ∈ N, ∀ γ', S.C p L0 γ γ' → γ' ∈ N') ∧ ∀ γ' ∈ N', ∃ γ ∈ N, S.C p L0 γ γ'

def IsSectionModule (p : ℕ) (L0 : IntermediateField K Ω) (N : Submodule L0 (S.X → Ω)) : Prop :=
  (∀ γ ∈ N, S.IsEquivariantFamily₃ L0 γ ∧ S.IsRegularSection L0 γ) ∧ S.Onto p L0 N N ∧ (∀ x, ∃ γ ∈ N, γ x ≠ 0) ∧
    ∀ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield L0 (B i)) → ∑ i, B i = 3 • S.b₀ → ∀ γ ∈ N,
      (fun x => T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3 * γ x) ∈ N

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
