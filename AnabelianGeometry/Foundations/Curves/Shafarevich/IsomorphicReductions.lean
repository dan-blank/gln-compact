import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.Constants
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative
import AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Defs
import AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CongruenceApproximation
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.FiniteLevelMonoid
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.GenerationData
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.FixingSubgroupIndex
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.StableSubfield
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison
import AnabelianGeometry.Foundations.Analysis.Equidistribution.WeylCriterion
import AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.ConjugacyAndApproximation
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice
import AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

namespace PadicSections.G.ShafarevichCurves
open _root_.PadicSections.B _root_.PadicSections.V PadicSections.G.UltralimitFunctionField IsLocalRing

def IsReductionOfMulTable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {T : Finset L} (D : DegreeOnePlaceMulTable E L T) {u : ValuationSubring E} [Field Fb]
    [Algebra (IsLocalRing.ResidueField u) Fb] (G : GoodRed E u L Fb) : Prop :=
  UnitsClosureSubring D.Z ≤ u.toSubring ∧ G.NoDefectBy D.x ∧ (∀ i, D.om i ∈ G.A) ∧ (∀ f ∈ T, G.A.valuation f = 1) ∧
  LinearIndependent (IsLocalRing.ResidueField u) (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)) ∧
  IntermediateField.adjoin (IsLocalRing.ResidueField u) (insert (G.red D.x) (Set.range fun i => G.red (D.om i))) = ⊤
end PadicSections.G.ShafarevichCurves
