import Mathlib
import AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation
import AnabelianGeometry.Foundations.LFunctions.PlacesAbove.FibreCriterion
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace ResidueFrobeniusPowers

variable {K : Type} [Field K]

theorem pow_fix (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K))) (F : HE.GK K) (i j : ℕ)
    (hij : i < j) (h : ∀ z : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, (F ^ i) (z : HE.Cl K) = (F ^ j) (z : HE.Cl K)) :
    F ^ (j - i) ∈ H := by
  rw [← OpenSubgroupFixedField₄.fixingSubgroup_fixedField_of_isOpen₂ H hO, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have e : F ^ j = F ^ i * F ^ (j - i) := by rw [← pow_add]; congr 1; omega
  have := h ⟨z, hz⟩
  rw [e, AlgEquiv.mul_apply] at this
  exact ((F ^ i).injective this).symm

end ResidueFrobeniusPowers
end G
end PadicSections
