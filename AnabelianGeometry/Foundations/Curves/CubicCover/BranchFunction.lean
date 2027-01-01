import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.DivisorDegree
import AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.HurwitzGenus
import AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders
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
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.PrimeFieldConstants
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.MinimalPolynomialCoefficients
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparableRoots
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.Main
import AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.SchmidtMain
import AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.MatchingPolynomials
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.GaussRingReduction
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveA

open B HR

variable {k : Type} [Field k]

def fx (k : Type) [Field k] : RatFunc k := RatFunc.X * (RatFunc.X - algebraMap k (RatFunc k) 1)

theorem fx_eq : fx k = algebraMap (Polynomial k) (RatFunc k)
    (Polynomial.X * (Polynomial.X - Polynomial.C 1)) := by
  rw [fx, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem branchFunction_ne_zero : fx k ≠ 0 := by
  rw [fx_eq]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2 ?_
  exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)

theorem branchFunction_not_cube : ∀ b : RatFunc k, b ^ 3 ≠ fx k := by
  intro b hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact branchFunction_ne_zero (by rw [← hb]; ring)
  have h1 := congrArg RatFunc.intDegree hb
  rw [show b ^ 3 = b * b * b by ring, RatFunc.intDegree_mul (mul_ne_zero hb0 hb0) hb0,
    RatFunc.intDegree_mul hb0 hb0, fx_eq, RatFunc.intDegree_polynomial] at h1
  have h2 : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  rw [h2] at h1
  omega

end ExG1CurveA
end G
end PadicSections
