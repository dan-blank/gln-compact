import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace SeparableFixingClosedSubgroup

open IntermediateField Pointwise

variable {K : Type} [Field K]

theorem fixingSubgroup_normal_of_normal (E : IntermediateField K (HE.Cl K)) (hE : Normal K E) :
    (E.fixingSubgroup : Subgroup (HE.GK K)).Normal := by
  refine ⟨fun τ hτ σ => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
  intro x hx
  have hmap := (normal_iff_forall_map_le'.1 hE) σ⁻¹
  have hx' : (σ⁻¹ : HE.GK K) x ∈ E := hmap ⟨x, hx, rfl⟩
  have h1 := hτ _ hx'
  change σ (τ (σ⁻¹ x)) = x
  rw [h1]
  exact σ.apply_symm_apply x

end SeparableFixingClosedSubgroup
end HR
end G
end PadicSections

end
