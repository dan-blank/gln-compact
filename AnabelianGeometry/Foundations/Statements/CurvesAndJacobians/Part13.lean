import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section WU

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

open scoped TensorProduct

def RationalTensorSubgroup (C₁ C₂ : Cv K Ω) (L : IntermediateField K Ω) : AddSubgroup (TensorFunctionField C₁ C₂) :=
  AddSubgroup.closure {t | ∃ f ∈ C₁.FunctionSubfieldOver L, ∃ f' ∈ C₂.FunctionSubfieldOver L, t = f ⊗ₜ[Ω] f'}

namespace Sf

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

def ev : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω :=
  if hh : ∃ e : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω, ∀ (f : C₁.F) (f' : C₂.F),
      e (f ⊗ₜ[Ω] f') = C₁.cf S.P₁ (un C₁ S.P₁) 0 f * C₂.cf S.P₂ (un C₂ S.P₂) 0 f' then Classical.choose hh
  else 0

def IsGenericFamilyDatum (h : ℕ) (L0 : IntermediateField K Ω) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ)
    (L : IntermediateField K Ω) (Ψ : S.X → Ω) : Prop :=
  IsAlgClosedFiniteTrdeg L ∧ G2 C₁ C₂ L S.P₁ S.P₂ ∧ ∃ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin n → T.M) (t : TensorFunctionField C₁ C₂),
    T.Gen h L0 a ∧ T.IsFixedOverSubfield L a ∧ (∀ j, T.IsFixedOverSubfield L (B j)) ∧ Kvc C₁ T S.π₁ a D.1 e₁ c₁ ∧
    Kvc C₂ T S.π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) ∧
    t ∈ U a D ∧ t ∈ RationalTensorSubgroup C₁ C₂ L ∧ ∑ j, B j = n • S.b₀ - S.m • a ∧
    ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
      Ψ x = S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) /
        T.ϑ (S.rep x + S.b₀) ^ n

def IsAdmissibleFunctionSubspace (h : ℕ) (L0 : IntermediateField K Ω) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ)
    (N : Submodule L0 (S.X → Ω)) : Prop :=
  (∀ γ ∈ N, S.IsEquivariantFamily₃ L0 γ) ∧ ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h L0 U n L Ψ →
    Ψ ∈ Submodule.span L (N : Set (S.X → Ω))

end Sf

end WU

def L2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (π : Ω →ₗ[(k0 K k Ω)] (k0 K k Ω)) (r : ℕ) (c : Fin r → Ω) (γ : Fin r → Ω),
      (∀ i, c i ∈ L) → (∀ i, IsAlgebraic (S.E₀ (k0 K k Ω)) (γ i)) →
      ∑ i, c i * γ i = 0 → ∑ i, (π (c i) : Ω) * γ i = 0

end PadicSections.G.Mv
