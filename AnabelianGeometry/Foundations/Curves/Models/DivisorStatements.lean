import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def B1 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ (f : Fk) (D : B.HDiv k Fk), f ≠ 0 →
    (B.IsDivOf k Fk f D ↔ B.IsDivOf Ω M.C.F (M.j f) (M.md D))

def B3 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk), M.ok →
  ∀ (T : ThetaVarietyData k Ω) (Φ : M.C.Frm) (d : M.C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω M.C.F) →+ Additive Ωˣ)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)), M.C.IsJacobianData (k0 k k Ω) T Φ d η iJ → T.IsThetaVariety p k M.C.g →
  ∀ (X : M.C.Dv) (m : ℕ), X ∈ B.DegreeZeroDivisors Ω M.C.F → m • X ∈ B.Prin Ω M.C.F → ¬ p ∣ m →
    ∃ D : B.HDiv k Fk, X - M.md D ∈ B.Prin Ω M.C.F

end PadicSections.G.Mv
