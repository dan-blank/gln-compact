import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerInduction
import AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Continuity
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.AbstractSeries
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.ZerosAndPoles
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TrivialValuationRing
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimePowerComposita
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation
import AnabelianGeometry.Foundations.Curves.GenericPoint.Ring
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Curves.MovingPoints.Admissibility
import AnabelianGeometry.Foundations.Curves.SeriesEvaluation.ValuesAtPlace
import AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import AnabelianGeometry.Foundations.Algebra.ReducedMonomials.Dimension
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.CommonPoleBound
import AnabelianGeometry.Foundations.Curves.MovingDivisor.Place
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.PlacesBelow
import AnabelianGeometry.Foundations.Curves.FieldMap.Multiplicative
import AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.OrdinaryGenus
import AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorDegree
import AnabelianGeometry.Foundations.Curves.ConstantField.Main
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.DiscretePlaces
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Restriction
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FrattiniIndexBound
import AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces
import AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedConstants
import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LimitPlaces
import AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.LayerExtension
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.LevelKernel
import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.Unipotence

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
