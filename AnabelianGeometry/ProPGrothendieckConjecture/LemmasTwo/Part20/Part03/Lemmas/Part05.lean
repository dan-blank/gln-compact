import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.WeightsInAnyDimension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.BallQuotientTorsion
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FieldOfDefinition
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.SmallLifts
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointOverLargerField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedBasis
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedFieldGenerators
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FrattiniSubgroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem exists_not_isOfFinOrder_cyclotomicCharacter (kb : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω] [IsGalois F Ω], ProPGrothendieck.IsSubPadic p F → ∃ s : Ω ≃ₐ[F] Ω, ¬ IsOfFinOrder (cyclotomicCharacter Ω p s.toRingEquiv))
    (sp : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K], ProPGrothendieck.IsSubPadic p K) (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (o : p ≠ 2) : ∃ s, ¬ IsOfFinOrder (cy p K Ω s) :=
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  kb o (sp p K)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
