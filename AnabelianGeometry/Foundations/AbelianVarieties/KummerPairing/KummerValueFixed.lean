import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerFunctionNumerator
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

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def KummerValueFixed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M), 2 ≤ m → ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → T.IsFixedOverSubfield (k0 K k Ω) a → HasThetaPullbackDatum C T π a 0 →
    ∃ b : T.M, T.IsFixedOverSubfield (k0 K k Ω) b ∧ KummerFunctionDenominator T m b x ≠ 0 ∧ KummerFunctionNumerator T m a b x ≠ 0 ∧
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
        σ (KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x) = KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x

end PadicSections.G.Mv
