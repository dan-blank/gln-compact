import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.PrimeFieldConstants
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.IntegralValuePower
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.MinimalPolynomialCoefficients
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparableRoots
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteInteger
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.Valuations.InertiaElements.InertiaClosed
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part02
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.FunctionField
import AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateSecond
import AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.RootsOfUnityConstant
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Frobenius
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerRoots
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.DivisibleOfFixed
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.DifferentialForms.PicardDivisibility
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.ClassMapInjective
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ValuationExtension
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Constants
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.InertiaReduction
import AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed
import AnabelianGeometry.Foundations.Curves.Chebotarev.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.NormDegree
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.Statements
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.MatchingPolynomials
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.GaloisOpenSubgroupFixing
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.InertiaKilled
import AnabelianGeometry.Foundations.FieldTheory.KummerTower.GaloisCorrespondence
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupFromParts
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusExtension
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Limit
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightL

open B HR

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  {π : E0 →* HE.GK K} {C : CurveFamilyAnyGenus p l n K π}

variable [Fact p.Prime] [CharP (HE.Cl K) p] {PL : Set (ValuationSubring (HE.Cl K))}

instance charP_kF : CharP (kF (K := K) p) p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff (HE.Cl K) p x, ← map_natCast (algebraMap (kF (K := K) p) (HE.Cl K)) x,
      map_eq_zero_iff _ (algebraMap (kF (K := K) p) (HE.Cl K)).injective]⟩

end CcGEightL
end G
end PadicSections

end
