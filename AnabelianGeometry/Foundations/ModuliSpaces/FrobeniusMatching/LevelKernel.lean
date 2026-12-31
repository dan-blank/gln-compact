import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FromOrderBound
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.GeneratorBound
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerInduction
import AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Families.BackAndForthArgument.Main
import AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.Ranks
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.PlaceTransport
import AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.OneSide
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.AbstractSeries
import AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.SmallKernels
import AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.OpenFrattini
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.GaloisRestriction
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.Existence
import AnabelianGeometry.Foundations.Families.BackAndForthGluing.LimitSide
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TrivialValuationRing
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimePowerComposita
import AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.MobiusTransformation
import AnabelianGeometry.Foundations.Curves.LinearSystems.PencilLocalOrders
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation
import AnabelianGeometry.Foundations.Curves.GenericPoint.Ring
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Curves.MovingPoints.LocalParameter
import AnabelianGeometry.Foundations.Algebra.WiebeTheorem.Main
import AnabelianGeometry.Foundations.Curves.SeriesEvaluation.InductionStep
import AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.EntryCoefficients
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.GlobalRegularity
import AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import AnabelianGeometry.Foundations.Algebra.ReducedMonomials.Dimension
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.CommonPoleBound
import AnabelianGeometry.Foundations.Curves.MovingDivisor.Place
import AnabelianGeometry.Foundations.Algebra.Elimination.TranscendenceDegree
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PicardTorsionCard
import AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.CompatibleLayerMaps
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlacesBelow
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.MatchingOrders
import AnabelianGeometry.Foundations.Curves.FieldMap.Multiplicative
import AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.OrdinaryGenus
import AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.FiniteLayerSeparation
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.DiscretePlaces
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import AnabelianGeometry.Foundations.Valuations.KummerRamification.StabilizerMovesRoot
import AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.ProperTrace
import AnabelianGeometry.Foundations.Families.UltraproductLimits.LargeSetStatements
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Symmetry
import AnabelianGeometry.Foundations.Families.UltraproductLimits.IsomorphismExtension
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.CanonicalGenerators
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Restriction
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FrattiniIndexBound
import AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.UltraproductAutomorphism
import AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.LimitOfPoles
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LimitPlaces
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Dimensions
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.PlacesSurjective
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.UniformizerTransfer
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.ConjugacyClass
import AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.Statement
import AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.GenusMonotone
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.PicardTorsionCount
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRanks.Lemmas
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.LayerExtension
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.UniformizerRoots
import AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.PlaceAbove

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence IntermediateField Topology
noncomputable section

theorem levelQuotientKernelLe_cpt {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] : CompactSpace (A ≃ₐ[L] A) := by
  let P : IntermediateField L A := perfectClosure L A
  have : Algebra.IsAlgebraic P A := Algebra.IsAlgebraic.tower_top (K := L) P
  have : Algebra.IsSeparable P A := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal P A := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have : IsGalois P A := ⟨⟩
  have hfix : ∀ (τ : A ≃ₐ[L] A) (x : A), x ∈ P → τ x = x := by
    intro τ x hx
    have h := Subsingleton.elim ((τ : A →ₐ[L] A).comp P.val) P.val
    exact congrArg (fun g => g ⟨x, hx⟩) h
  let f : (A ≃ₐ[P] A) →* (A ≃ₐ[L] A) :=
    { toFun := fun σ => σ.restrictScalars L
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun τ =>
    ⟨{ τ with commutes' := fun r => hfix τ _ r.2 }, AlgEquiv.ext fun _ => rfl⟩
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one]
    intro B hB
    rw [krullTopology_mem_nhds_one_iff] at hB
    obtain ⟨E, hEf, hEB⟩ := hB
    obtain ⟨S, hS⟩ : E.FG := essFiniteType_iff.1 inferInstance
    have hle : ∀ x ∈ E, x ∈ adjoin P (S : Set A) := by
      intro x hx
      rw [← hS] at hx
      exact (adjoin_le_iff (T := (adjoin P (S : Set A)).restrictScalars L)).2
        (subset_adjoin P _) hx
    have : FiniteDimensional P (adjoin P (S : Set A)) :=
      finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    rw [Filter.mem_map]
    refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff P A _).2
      ⟨adjoin P (S : Set A), inferInstance, subset_rfl⟩) ?_
    intro σ hσ
    apply hEB
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    exact hσ x (hle x hx)
  exact ⟨by simpa [Set.range_eq_univ.mpr hsurj] using isCompact_univ.image hcont⟩

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
