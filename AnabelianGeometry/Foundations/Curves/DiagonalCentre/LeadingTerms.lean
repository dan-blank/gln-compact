import Mathlib
import AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.TwistedReduction
import AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main02

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def LeadingTermsBaseField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m →
  ∀ s₁ : Sp Ω, S.Dvx (k0 K k Ω) x s₁ x₀ →
  ∀ e ∈ S.E₀ (k0 K k Ω), e ≠ 0 → ∃ (j : ℤ) (f : C.F), f ≠ 0 ∧ S.IsLeadingCoefficient (k0 K k Ω) s₁ j e f

end PadicSections.G
