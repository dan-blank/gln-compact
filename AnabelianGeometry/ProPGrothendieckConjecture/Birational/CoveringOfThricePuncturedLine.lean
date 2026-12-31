import AnabelianGeometry.ProPGrothendieckConjecture.Birational.FieldTowers
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerDefs

noncomputable section
namespace ProPGrothendieck.Birational₂
structure Bd extends Fd where
  C : Set (ValuationSubring F)
  fin : C.Finite
  one : Algebra.trdeg L F = 1
  alg : Algebra.IsAlgebraic ℚ L
  ncl : ¬ IsAlgClosed L
  hyp : ∀ p : ℕ, p.Prime → ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p}
  tri : ∃ u, HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C u ∧ HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C (1 - u)
def Bd.T (X : Bd) : IntermediateField X.F X.Ω := IntermediateField.fixedField ((NuS X.F X.C Set.univ).map (Ge X.F).subtype)
abbrev Bd.P (X : Bd) := X.T ≃ₐ[X.F] X.T
def FixesAlgebraicNumbers {T : Type} [Field T] (g : T → T) : Prop := ∀ z, IsAlgebraic ℤ z → g z = z
end ProPGrothendieck.Birational₂
