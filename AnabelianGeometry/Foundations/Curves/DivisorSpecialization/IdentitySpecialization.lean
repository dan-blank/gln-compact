import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuesInBaseField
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
import AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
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
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ConstantOfTrivialDivisor
import AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.LiftedDerivationRegular
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
import AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.ChartData
import AnabelianGeometry.Foundations.Curves.GaloisOrbits.GenericPointInfiniteOrbit
import AnabelianGeometry.Foundations.Curves.Divisors.PrincipalDegreeZero

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IdentitySpecialization (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := SubringClass.subtype (⊤ : ValuationSubring Ω)
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := fun h => by simp [h] at ha
    exact ⟨⟨a, ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩, Subtype.ext (by simp [h0]),
      Subtype.ext (by simp [h0])⟩, rfl⟩⟩

end PadicSections.G.Mv
