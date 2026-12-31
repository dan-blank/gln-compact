import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement
import AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Closed
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace ConstantFixingSubgroup

variable {K : Type} [Field K]

theorem stab_closed (x : HE.Cl K) : IsClosed {g : HE.GK K | g x = x} := by
  let S : Subgroup (HE.GK K) :=
    { carrier := {g | g x = x}
      mul_mem' := fun {a b} ha hb => by
        show (a * b) x = x
        rw [AlgEquiv.mul_apply, show b x = x from hb, show a x = x from ha]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        show a⁻¹ x = x
        have h : a x = x := ha
        calc a⁻¹ x = a⁻¹ (a x) := by rw [h]
          _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] }
  exact S.isClosed_of_isOpen (isOpen_galois_stabilizer₂ x)

end ConstantFixingSubgroup
end HR
end G
end PadicSections
