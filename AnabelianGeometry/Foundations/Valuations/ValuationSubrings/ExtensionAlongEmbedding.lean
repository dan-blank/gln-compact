import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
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
import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorPoles
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.UnramifiedRestriction
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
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
