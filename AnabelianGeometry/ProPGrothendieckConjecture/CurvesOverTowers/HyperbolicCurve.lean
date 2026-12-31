import AnabelianGeometry.ProPGrothendieckConjecture.Birational.CurveOverAlgebraicNumbers

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open IntermediateField ProPGrothendieck.Birational₂
structure HyperbolicCurve extends Fd where
  C : Set (ValuationSubring F)
  fin : C.Finite
  one : Algebra.trdeg L F = 1
  hyp : ∀ p : ℕ, p.Prime → ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p}
def HyperbolicCurve.T (X : HyperbolicCurve) : IntermediateField X.F X.Ω := fixedField ((NuS X.F X.C Set.univ).map (Ge X.F).subtype)
abbrev HyperbolicCurve.P (X : HyperbolicCurve) := X.T ≃ₐ[X.F] X.T
def HyperbolicCurve.FixesConstants₄ (X : HyperbolicCurve) (g : X.T → X.T) : Prop := ∀ z : X.T, IsAlgebraic X.L (z : X.Ω) → g z = z
def HyperbolicCurve.IsAffineCurve (X : HyperbolicCurve) : Prop := ∃ V : ValuationSubring X.Ω, IsPlaceTrivialOnConstants X.L V ∧ V.comap (algebraMap X.F X.Ω) ∈ X.C
end ProPGrothendieck.CurvesOverTowers
