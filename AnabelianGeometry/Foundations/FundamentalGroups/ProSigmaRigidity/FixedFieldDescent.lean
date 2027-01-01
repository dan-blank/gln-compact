import Mathlib
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.Curves.ConstantExtension.ResidueEmbedding
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochVanishing
import AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.Minimum
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusIntegralDerivative
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusBasis
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.DiscreteOfBound
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.ValueGroupCosets
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusRank
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import AnabelianGeometry.Foundations.Curves.Specialization.SecondGeneratorDegree
import AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.Uniqueness
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationOnLevels
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.DivisorDegree
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.HurwitzGenus
import AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.IntegralClosurePrimes
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.PrincipalIdealNorm
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField
import AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorPoles
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import AnabelianGeometry.Foundations.Curves.DivisorNorm.PlacesAsPrimes
import AnabelianGeometry.Foundations.Curves.DivisorNorm.OrdersAsMultiplicities
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush
import AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive
import AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessCharZeroFiniteField
import AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PushforwardDegree
import AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Main
import AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Main
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.Iterates
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.UnramifiedRestriction
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def sigmaFixedLayer (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (Si : Set ℕ)
    (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) : IntermediateField L A :=
  (IntermediateField.fixedField N).map (sgT k L A Si S).val

instance fixedLayer_algebra (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) :
    Algebra k (sigmaFixedLayer k L A Si S N) :=
  intermediateFieldConstAlgebra k L A (sigmaFixedLayer k L A Si S N)

instance fixedLayer_isScalarTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) (N : Subgroup (sigmaGaloisGroup k L A Si S)) :
    IsScalarTower k L (sigmaFixedLayer k L A Si S N) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end ProSigmaTower
end G
end PadicSections
