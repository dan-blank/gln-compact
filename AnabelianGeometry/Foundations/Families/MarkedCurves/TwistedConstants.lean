import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootResidue
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.Main
import AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.SchmidtMain
import AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus

noncomputable section

namespace PadicSections
namespace G
namespace TwistedConstantsFunctionField

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

abbrev twA (σ : k ≃+* k) : Algebra k L := ((algebraMap k L).comp (σ : k →+* k)).toAlgebra

def twistedConstantsPlace (σ : k ≃+* k) (V : HPlace k L) : @HPlace k L _ _ (twA σ) :=
  ⟨V.1, fun c => V.2.1 (σ c), V.2.2⟩

@[simp] theorem twistedConstantsPlace_val (σ : k ≃+* k) (V : HPlace k L) : (twistedConstantsPlace σ V).1 = V.1 := rfl

end TwistedConstantsFunctionField
end G
end PadicSections
