import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

open scoped Pointwise

namespace PadicSections
namespace G
namespace ConstantFixingAutomorphisms

theorem fix_constantExtension_of_fix_constants {p : ℕ} [Fact p.Prime] (σ : HE.GK (RatFunc (ZMod p)))
    (h : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c) :
    ∀ x ∈ HE.kz (F := ZMod p) p, σ x = x := by
  intro x hx
  have hle : HE.kz (F := ZMod p) p ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [HE.kz, IntermediateField.adjoin_le_iff]
    intro c hc
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) c := by
      rw [Subgroup.zpowers_le]
      exact h c hc
    exact hst hf
  have := hle hx
  rw [IntermediateField.mem_fixedField_iff] at this
  exact this σ (Subgroup.mem_zpowers σ)

def liftToConstantExtension {p : ℕ} [Fact p.Prime] (σ : HE.GK (RatFunc (ZMod p)))
    (h : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c) :
    HE.Cl (RatFunc (ZMod p)) ≃ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p)) :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => fix_constantExtension_of_fix_constants σ h x x.2)

@[simp] theorem liftToConstantExtension_apply {p : ℕ} [Fact p.Prime] (σ : HE.GK (RatFunc (ZMod p)))
    (h : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c) (x : HE.Cl (RatFunc (ZMod p))) :
    liftToConstantExtension σ h x = σ x := rfl

end ConstantFixingAutomorphisms
end G
end PadicSections
