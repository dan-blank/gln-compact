import Mathlib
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
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LevelSubgroup

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open B

section Lay

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

abbrev kernelFixedField₂ {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) : Type :=
  IntermediateField.fixedField lam.ker

instance lyY_alg {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) :
    Algebra k (kernelFixedField₂ lam) :=
  ((algebraMap L (kernelFixedField₂ lam)).comp (algebraMap k L)).toAlgebra

end Lay

end GenusOneLevelSubgroup
end G
end PadicSections
