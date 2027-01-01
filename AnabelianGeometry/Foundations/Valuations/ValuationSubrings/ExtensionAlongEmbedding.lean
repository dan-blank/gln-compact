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
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
import AnabelianGeometry.Foundations.Curves.ReductionOfAction.Part02
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.DivisorDegree
import AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.HurwitzGenus
import AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorPoles
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringExtendsAlongEmbedding

theorem exists_comap_eq {T Ω : Type} [Field T] [Field Ω] (ι : T →+* Ω) (W : ValuationSubring T) :
    ∃ Wt : ValuationSubring Ω, Wt.comap ι = W := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp W.subtype)
  refine ⟨A, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxW
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
    have hx0 : x ≠ 0 := fun h => hxW (h ▸ W.zero_mem)
    have hu : IsUnit (((ι.comp W.subtype).codRestrict A.toSubring hA) ⟨x⁻¹, hinv⟩) := by
      refine IsUnit.of_mul_eq_one (⟨ι x, hx⟩ : A.toSubring) ?_
      apply Subtype.ext
      show ι x⁻¹ * ι x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero ι).mpr hx0)]
    obtain ⟨v, hv⟩ := (IsLocalHom.map_nonunit _ hu).exists_right_inv
    have : (v : T) = x := by
      have h1 := congrArg Subtype.val hv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h1
      field_simp at h1
      exact h1
    exact hxW (this ▸ v.2)
  · intro hx
    exact hA ⟨x, hx⟩

end ValuationSubringExtendsAlongEmbedding
end G
end PadicSections
