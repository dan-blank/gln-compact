import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01
import AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CanonicalDivisorReductionStable : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → Finsupp.mapDomain rp Δ.K₀ = Δ.K₀

end PadicSections.G.Mv
