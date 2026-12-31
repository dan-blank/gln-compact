import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.OpenSubgroups
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RebasedAction
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeMagnus
import AnabelianGeometry.Foundations.GroupTheory.MagnusMap.TruncatedMagnusMap
import AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import AnabelianGeometry.Foundations.GroupTheory.GradedLieRing.LieRing
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import AnabelianGeometry.Foundations.Valuations.GaussValuation.ResidueData
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LayerAtCusp
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.GroupOfLifts
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRootOfUniformizer
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueAlgebraic
import AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.IntegralResidues
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.GaloisAction
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Surjection
import AnabelianGeometry.Foundations.Curves.DualCohomology.RiemannRochSpaces
import AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Values
import AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer
import AnabelianGeometry.Foundations.Valuations.ResidueFields.Cardinality
import AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.SplittingRamificationStatement
import AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FrobeniusConjugation
import AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.KernelConjugation
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.Families.MarkedCurves.GaloisActionOnPlaces

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

open UnramifiedTowerFamily TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

section
variable {K : Type} [Field K]

theorem inertAt_conj_act {ι i : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.InertAt i u) :
    HE.InertAt (ι * i * ι⁻¹) (HE.act ι u) := by
  have := GaloisActionValuationRings.inert_conj ι⁻¹ i (HE.act ι u) (by rw [GaloisActionValuationRings.act_inv]; exact h)
  rwa [inv_inv] at this

end

end ModTwoSections
end G
end PadicSections
