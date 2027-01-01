import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootResidue
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.Main
import AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.SchmidtMain
import AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree
import AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochZeroDivisor
import AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochUpperBound
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G
namespace CapCntZ

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem div_exists (hF : IsFunField ka K) {f : K} (hf : f ≠ 0) :
    ∃ D : HDiv ka K, IsDivOf ka K f D := by
  classical
  choose t ht hn using fun V => (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).1
  choose n hnV using fun V => hn V f hf
  have hval1 : ∀ V : HPlace ka K, V.1.valuation f = 1 → n V = 0 := by
    intro V h1
    have e : V.1.valuation (t V) ^ (n V) = V.1.valuation (t V) ^ (0 : ℤ) := by
      rw [zpow_zero, ← h1, hnV V]
    exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V (ht V) e
  have hsupp : {V | n V ≠ 0} ⊆ {V : HPlace ka K | V.1.valuation f < 1} ∪
      {V : HPlace ka K | V.1.valuation f⁻¹ < 1} := by
    intro V hV
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    apply hV
    apply hval1
    refine le_antisymm ?_ hc.1
    by_contra h
    have h' : 1 < V.1.valuation f := lt_of_not_ge h
    have := one_lt_mul_of_lt_of_le' h' hc.2
    rw [← map_mul, mul_inv_cancel₀ hf, map_one] at this
    exact lt_irrefl _ this
  have hfin : (Function.support n).Finite := by
    by_cases halg : IsAlgebraic ka f
    · obtain ⟨c, rfl⟩ := hF.2.2 f halg
      have hc : c ≠ 0 := by rintro rfl; exact hf (map_zero _)
      refine Set.finite_empty.subset ?_
      intro V hV
      refine hV (hval1 V ?_)
      have h1 := V.2.1 c
      have h2 := V.2.1 c⁻¹
      have hu : IsUnit (⟨algebraMap ka K c, h1⟩ : V.1) :=
        IsUnit.of_mul_eq_one ⟨algebraMap ka K c⁻¹, h2⟩
          (Subtype.ext (by simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]; rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
      exact (V.1.valuation_eq_one_iff _).mp hu
    · have hxi : Transcendental ka f⁻¹ := fun h => halg (IsAlgebraic.inv_iff.1 h)
      exact ((finite_zeros_of_transcendental hF halg).union (finite_zeros_of_transcendental hF hxi)).subset hsupp
  refine ⟨Finsupp.ofSupportFinite n hfin, fun V s hs => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, hnV V, valuation_eq_of_isUnif₂₀ (ht V) hs]

end CapCntZ
end G
end PadicSections
