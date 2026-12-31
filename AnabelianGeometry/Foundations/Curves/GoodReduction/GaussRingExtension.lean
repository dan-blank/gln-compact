import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import AnabelianGeometry.Foundations.Curves.ResidueUnramified.CompositeValuation
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.StabiliserImage
import AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.ResidueCharacter
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation
import AnabelianGeometry.Foundations.Curves.ResidueTower.Defs
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.GaussCriterion
import AnabelianGeometry.Foundations.Valuations.ReductionData.Statements
import AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ConjugatePlaceStabilizer
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ChevalleyExtension
import AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.Main
import AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceCount
import AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.CompositeValuation
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesisTransport
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Families.TowerTransport.ValuationComap
import AnabelianGeometry.Foundations.Valuations.ResidueExtension.AbelianGalois
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.Curves.UnramifiedKummer.PicardTorsion
import AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.LayerStatements
import AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.KummerCharacter
import AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.InertiaMovesRoot
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.InertiaOnUnits
import AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.StableRing
import AnabelianGeometry.Foundations.Curves.GenusMonotone.PrimeDegreeStep
import AnabelianGeometry.Foundations.Curves.KummerGenus.PicardClassMap
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimePowerComposita
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import AnabelianGeometry.Foundations.Curves.KummerPlaceSeparation.RootIntegral
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.ProductValuation
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.ConstantOnClasses
import AnabelianGeometry.Foundations.Curves.SeparatingFunction.CompositeValuation
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers
import AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.DecompositionLemmas
import AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceStatements
import AnabelianGeometry.Foundations.Curves.FrobeniusTwists.SeparatingElement
import AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ValuesAtPlaces
import AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import AnabelianGeometry.Foundations.Curves.FixedPlaces.DivisorValuation
import AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.ValuationRingExtension
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ExtensionComparison
import AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.GaloisRestrictionHom
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.InertiaLifting

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingUniqueExtension₃

open B TowerReductionStatements Polynomial

theorem val_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < V.valuation x := (Valuation.pos_iff _).2 hx
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ hpos]
    exact ⟨fun h => ⟨hx, h.le, h.ge⟩, fun h => le_antisymm h.2.1 h.2.2⟩

theorem val_one_comap {F E : Type} [Field F] [Field E] (g : F →+* E) (W : ValuationSubring E) (x : F) :
    (W.comap g).valuation x = 1 ↔ W.valuation (g x) = 1 := by
  rw [val_one_iff, val_one_iff, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_ne_zero_iff g g.injective]

end GaussRingUniqueExtension₃
end G
end PadicSections
