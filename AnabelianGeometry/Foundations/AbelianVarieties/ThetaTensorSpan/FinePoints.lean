import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.TensorExpansion

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanTransferFunction

def Fine {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} (C : Cv K Ω)
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (L0 : IntermediateField K Ω) (b : T.M) : Prop :=
  T.IsFixedOverSubfield L0 b ∧ ∀ (V : C.CurvePlace₂) (y : T.M), ¬ C.IsRationalPointOver L0 V → π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0

def Phi : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
    ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ (a : T.M), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
    ∀ (D D' : C₁.Dv × C₂.Dv) (e₁ e₁' : T.M → C₁.F) (e₂ e₂' : T.M → C₂.F) (c₁ c₁' : C₁.CurvePlace₂ → T.M → Ωˣ)
      (c₂ c₂' : C₂.CurvePlace₂ → T.M → Ωˣ), Kvc C₁ T π₁ a D.1 e₁ c₁ ∧ Kvc C₂ T π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) → Kvc C₁ T π₁ a D'.1 e₁' c₁' ∧ Kvc C₂ T π₂ a D'.2 e₂' c₂' ∧ (∀ b, T.IsFixedOverSubfield L b → e₁' b ∈ C₁.FunctionSubfieldOver L ∧ e₂' b ∈ C₂.FunctionSubfieldOver L) →
    ∃ (φ₁ : C₁.F) (φ₂ : C₂.F) (E : C₁.Dv × C₂.Dv), φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧ φ₁ ∈ C₁.FunctionSubfieldOver L ∧ φ₂ ∈ C₂.FunctionSubfieldOver L ∧
      B.IsDivOf Ω C₁.F φ₁⁻¹ E.1 ∧ B.IsDivOf Ω C₂.F φ₂⁻¹ E.2 ∧ D' - E = D ∧
      (∀ b, Fine C₁ π₁ (k0 K k Ω) b → e₁' b = φ₁ * e₁ b) ∧ (∀ b, Fine C₂ π₂ (k0 K k Ω) b → e₂' b = φ₂ * e₂ b)

end SpanTransferFunction

end PadicSections.G.Mv
