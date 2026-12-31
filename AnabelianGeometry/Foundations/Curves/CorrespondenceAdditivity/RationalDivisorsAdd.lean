import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10
import AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
import AnabelianGeometry.Foundations.Curves.Divisors.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
import AnabelianGeometry.Foundations.Curves.ResidueReduction.ValuationSubringDivisibility
import AnabelianGeometry.Foundations.Curves.ThetaSpecialization.FixedPlaces
import AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main
import AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.AlgebraicDescent
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RationalDivisorsAdd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X X' : C.Dv), X ∈ RationallySpannedDivisors C L → X' ∈ RationallySpannedDivisors C L → X + X' ∈ RationallySpannedDivisors C L

end PadicSections.G.Mv
