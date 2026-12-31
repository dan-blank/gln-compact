import Mathlib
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
import AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import AnabelianGeometry.Foundations.Curves.PlaceTransport.BaseFieldTower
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

def resHom (u : ValuationSubring (HE.Cl K)) : HR.kF (K := K) p →+* IsLocalRing.ResidueField u :=
  (IsLocalRing.residue u).comp ((HR.kF (K := K) p).subtype.codRestrict u (constant_mem_valuationSubring₄ p u))

end Res


section Tr

variable {k k' Lb Ab : Type} [Field k] [Field k'] [Field Lb] [Algebra k Lb] [Field Ab] [Algebra Lb Ab]
  (ψ : k' ≃+* k)

@[instance_reducible] def algebraViaConstantIso : Algebra k' Lb := ((algebraMap k Lb).comp ψ.toRingHom).toAlgebra

theorem algebraViaConstantIso_apply (c : k') : @algebraMap k' Lb _ _ (algebraViaConstantIso ψ) c = algebraMap k Lb (ψ c) := rfl

theorem hcK : letI := algebraViaConstantIso (Lb := Lb) ψ
    ∀ x : k, algebraMap k Lb x = algebraMap k' Lb (ψ.symm x) := by
  let _ := algebraViaConstantIso (Lb := Lb) ψ
  intro x
  rw [algebraViaConstantIso_apply, RingEquiv.apply_symm_apply]

end Tr

end ResidueTowerPlaces
end G
end PadicSections
