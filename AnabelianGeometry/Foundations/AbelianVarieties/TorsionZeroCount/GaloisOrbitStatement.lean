import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.GenericPointData
import AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.ProductFibreCount

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ZeroLocusGaloisAction

def TorsionSingleGaloisOrbit : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, T.IsThetaVariety p k C.g → ∀ Φ d η i P τ z E₁, GenericPointData.GenericPointJacobianSetup K k Ω C T Φ d η i P τ z E₁ →
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : T.M, j ^ 2 • x - z ∈ T.Λ → ∀ h ∈ T.TorsionPreimageSubgroup (j ^ 2),
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) ∧ σ • x - x - h ∈ T.Λ

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

end ZeroLocusGaloisAction

end PadicSections.G.Mv
