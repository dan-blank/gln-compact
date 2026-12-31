import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValuesStatement
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.BoundedSpace
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanningFamilyExistsBound

def FmE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ (r : ℕ) (γ : Fin r → S.X → Ω), (∀ i, S.IsEquivariantFamily₃ (k0 K k Ω) (γ i)) ∧
    ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
      Ψ ∈ Submodule.span L (Set.range γ)

end SpanningFamilyExistsBound

end PadicSections.G.Mv
