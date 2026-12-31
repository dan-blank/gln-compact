import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences

noncomputable section

open Classical

namespace PadicSections.G.CorrespondenceCore

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def CoR : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C : Cv K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsCurveModelWithThetaCharacteristic → C.IsJacobianData (k0 K k Ω) T Φ d η i →
  ∀ y : T.M, ∃ (y₁ : T.M) (D₁ : C.Dv) (m : ℕ), cl T y₁ = cl T y ∧ 0 ≤ D₁ ∧ C.ℓ D₁ = 1 ∧
    (i y₁ : C.Dv) = D₁ - C.nInf (m : ℤ)

end PadicSections.G.CorrespondenceCore
