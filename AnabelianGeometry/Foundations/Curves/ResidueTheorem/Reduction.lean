import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CanonicalDivisorDegreeDimension : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  B.HDiv.deg Δ.K₀ = 2 * (C.g : ℤ) - 2 ∧ C.ℓ Δ.K₀ = C.g

end PadicSections.G.Mv
