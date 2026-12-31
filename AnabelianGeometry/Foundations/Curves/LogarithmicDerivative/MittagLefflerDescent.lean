import Mathlib
import AnabelianGeometry.Foundations.Curves.GaloisOrbits.GenericPointInfiniteOrbit
import AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ConstantOfTrivialDivisor
import AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Rationality
import AnabelianGeometry.Foundations.Curves.GeneralPoints.Main
import AnabelianGeometry.Foundations.Curves.RationalPlaces.LocalRingMain
import AnabelianGeometry.Foundations.Curves.RationalPlaces.ClosedFieldCriterion
import AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Rationality
import AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Uniqueness
import AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main
import AnabelianGeometry.Foundations.Curves.PlaceSpecialization.RelativeMain
import AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.FromSymmetricBilinear
import AnabelianGeometry.Foundations.Curves.GeneralPoints.Connectedness
import AnabelianGeometry.Foundations.Curves.GeneralPoints.Avoidance
import AnabelianGeometry.Foundations.Curves.Frames.Main
import AnabelianGeometry.Foundations.Curves.DivisorClassField.Main
import AnabelianGeometry.Foundations.Curves.TorsionReduction.Main
import AnabelianGeometry.Foundations.Curves.GenericTuples.Main
import AnabelianGeometry.Foundations.Curves.GenericTuples.GenericDimension
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.Main
import AnabelianGeometry.Foundations.Curves.ClassRepresentatives.GenericMain
import AnabelianGeometry.Foundations.Curves.ThetaSpecialization.JacobianMain
import AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.Main
import AnabelianGeometry.Foundations.Curves.Frames.GaloisEquivariance
import AnabelianGeometry.Foundations.Curves.ThetaSymmetry.Main
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Main
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.Main
import AnabelianGeometry.Foundations.Curves.MovingMultiples.Main
import AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Main
import AnabelianGeometry.Foundations.Curves.CurveWithForm.ZeroGroup
import AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow
import AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuesInBaseField
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms
import AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionData
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def MittagLefflerDescent : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ ζ : C.CurvePlace₂ →₀ C.F, (∀ U, ζ U ∈ C.FunctionSubfieldOver (k0 K k Ω)) → (∀ U ∈ ζ.support, C.IsRationalPointOver (k0 K k Ω) U) →
    ∀ φ : C.F, IsCongruentModAdeles C 0 ζ φ → ∃ φ₀ ∈ C.FunctionSubfieldOver (k0 K k Ω), IsCongruentModAdeles C 0 ζ φ₀

end PadicSections.G.Mv
