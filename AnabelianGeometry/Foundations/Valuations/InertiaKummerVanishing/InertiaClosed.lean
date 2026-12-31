import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def absGaloisInertiaSubgroup (s : ValuationSubring (Cl K)) : Subgroup (GK K) where
  carrier := {g | InertAt g s}
  one_mem' := by
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show g (h a) ∈ s ↔ a ∈ s
      rw [hg1, hh1]
    · show s.valuation (g (h a) - a) < 1
      have hha : h a ∈ s := (hh1 a).2 ha
      have e : g (h a) - a = (g (h a) - h a) + (h a - a) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hg2 _ hha) (hh2 a ha))
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    have key : ∀ a, g (g⁻¹ a) = a := fun a => by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · rw [← hg1 (g⁻¹ a), key]
    · have hb : g⁻¹ a ∈ s := (hg1 _).1 (by rw [key]; exact ha)
      have := hg2 _ hb
      rw [key] at this
      rw [← Valuation.map_neg, neg_sub]
      exact this

end G
end PadicSections

end
