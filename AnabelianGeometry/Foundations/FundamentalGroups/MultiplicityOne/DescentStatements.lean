import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField

def MultiplicityOne₂.HasOnlyZeroAndOnlyPole {k L : Type} [Field k] [Field L] [Algebra k L] (P P₀ : HPlace k L) (f : L) : Prop :=
  f ≠ 0 ∧ ∀ V : HPlace k L, (f ∉ V.1 ↔ V = P₀) ∧ (f⁻¹ ∉ V.1 ↔ V = P)
end G
end PadicSections
