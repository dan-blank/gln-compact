import Mathlib
import AnabelianGeometry.Foundations.Curves.GenericValues.Main
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.AlgebraicDescent
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import AnabelianGeometry.Foundations.Curves.ConstantField.Main
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerHypotheses
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LiftedDerivationRegular : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F), k0 K k Ω ≤ E →
    DerOn E.toSubfield D → IsDerivationLiftToFunctions C E D δ → δ Δ.t₀ = 0 → Δ.IsPolarPartOfDerivation E δ (Finsupp.single C.inf 0)

end PadicSections.G.Mv
