import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AutomorphicHypotheses
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
section

open scoped NumberField Pointwise TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions

theorem gal_ext {k N : Fld} (hN : GalOver k N) : IsGalois k (IntermediateField.extendScalars hN.1) := by
  have : IsGalois k Qb := IsGalois.tower_top_of_isGalois ℚ k Qb
  rw [← InfiniteGalois.normal_iff_isGalois]
  refine ⟨fun n hn s => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
  exact mem_Gal.1 (hN.2 (s.restrictScalars ℚ) (mem_Gal.2 fun x hx => s.commutes ⟨x, hx⟩)
    (n.restrictScalars ℚ) (mem_Gal.2 hn))

theorem deg_ext {k N : Fld} [FiniteDimensional ℚ k] (h : k ≤ N) :
    Module.finrank k (IntermediateField.extendScalars h) = (Gal N).relIndex (Gal k) := by
  have h1 := Module.finrank_mul_finrank ℚ k (IntermediateField.extendScalars h)
  have h2 := Subgroup.relIndex_mul_index (Gal_anti h)
  have h3 : Module.finrank ℚ k = (Gal k).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb k
  have h4 : Module.finrank ℚ N = (Gal N).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb N
  rw [← h3, ← h4, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h1.trans h2.symm)

end DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
end
section

open scoped NumberField Pointwise TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup
open LocalNormsAndGaloisExtensions

theorem LocalNormsAndGaloisExtensions.nf_ext {k N : Fld} (h : k ≤ N) (f : FiniteDimensional ℚ N) :
    NumberField (IntermediateField.extendScalars h) ∧
      FiniteDimensional k (IntermediateField.extendScalars h) := by
  have : FiniteDimensional ℚ (IntermediateField.extendScalars h) := f
  exact ⟨NumberField.mk, Module.Finite.of_restrictScalars_finite ℚ _ _⟩

end DefiniteUnitaryGroup
end
