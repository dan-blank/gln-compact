import AnabelianGeometry.ProPGrothendieckConjecture.Birational.CoveringOfThricePuncturedLine

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
structure CurveDefinedOverAlgebraicNumbers extends Fd where
  C : Set (ValuationSubring F)
  fin : C.Finite
  one : Algebra.trdeg L F = 1
  ncl : ¬ IsAlgClosed L
  hyp : ∀ p : ℕ, p.Prime → ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p}
  nf : ∃ (u : Ω) (A : Finset Ω), HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C u ∧ HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C (1 - u) ∧ F ⊔ algebraicClosure L Ω = adjoin L A ⊔ algebraicClosure L Ω ∧
    (∀ a ∈ A, IsAlgebraic (Algebra.adjoin ℤ {u}) a) ∧ ∀ V, IsPlaceTrivialOnConstants L V → V.comap (algebraMap F Ω) ∈ C → ∃ c, IsAlgebraic ℤ c ∧ V.valuation (u - c) ≠ 1
def CurveDefinedOverAlgebraicNumbers.T (X : CurveDefinedOverAlgebraicNumbers) : IntermediateField X.F X.Ω := fixedField ((NuS X.F X.C Set.univ).map (Ge X.F).subtype)
abbrev CurveDefinedOverAlgebraicNumbers.P (X : CurveDefinedOverAlgebraicNumbers) := X.T ≃ₐ[X.F] X.T
end ProPGrothendieck.Birational₂
