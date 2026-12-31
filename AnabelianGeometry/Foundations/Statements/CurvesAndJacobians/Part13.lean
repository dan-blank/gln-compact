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

namespace Sf

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

def ev : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω :=
  if hh : ∃ e : TensorFunctionField C₁ C₂ →ₗ[Ω] Ω, ∀ (f : C₁.F) (f' : C₂.F),
      e (f ⊗ₜ[Ω] f') = C₁.cf S.P₁ (un C₁ S.P₁) 0 f * C₂.cf S.P₂ (un C₂ S.P₂) 0 f' then Classical.choose hh
  else 0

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
