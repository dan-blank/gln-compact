import Mathlib
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation
import AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.Main
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.Defs
import AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements
import AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.ExtensionModel
import AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.ConstantExtensionField
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorDegree
import AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.StableRing
import AnabelianGeometry.Foundations.Curves.GenusMonotone.PrimeDegreeStep
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimePowerComposita
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.RootIntegral
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers
import AnabelianGeometry.Foundations.Curves.FrobeniusTwists.SeparatingElement
import AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ValuesAtPlaces
import AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import AnabelianGeometry.Foundations.Curves.FixedPlaces.DivisorValuation
import AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.ValuationRingExtension
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ExtensionComparison
import AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import AnabelianGeometry.Foundations.Curves.PlaceTransport.BaseFieldPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteResidueField
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace ResidueTowerPlaces

open B TowerReductionStatements

section Res

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem constant_mem_valuationSubring₄ (u : ValuationSubring (HE.Cl K)) (c : HR.kF (K := K) p) : (c : HE.Cl K) ∈ u := by
  obtain ⟨M, hM, hc⟩ := (ConstantFieldCharP.mem_constantField (K := K) p).1 c.2
  exact (AutomorphismDegreeMod.mem_u (K := K) p hM hc u).1

end Res


end ResidueTowerPlaces
end G
end PadicSections
