import Mathlib
import AnabelianGeometry.Foundations.Valuations.InertiaElements.TameInertiaReduction

noncomputable section

namespace PadicSections
namespace G
namespace InertiaGroupClosed

variable {C : Type} [Field C]

def sub (w : ValuationSubring (HE.Cl C)) : Subgroup (HE.GK C) where
  carrier := {g | HE.InertAt g w}
  one_mem' := ⟨fun a => by simp, fun a _ => by simp⟩
  mul_mem' := by
    intro g k hg hk
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show g (k a) ∈ w ↔ a ∈ w
      rw [hg.1, hk.1]
    · show w.valuation (g (k a) - a) < 1
      have hka : k a ∈ w := (hk.1 a).2 ha
      have : g (k a) - a = (g (k a) - k a) + (k a - a) := by ring
      rw [this]
      exact Valuation.map_add_lt _ (hg.2 _ hka) (hk.2 _ ha)
  inv_mem' := by
    intro g hg
    have key : ∀ a, g⁻¹ a ∈ w ↔ a ∈ w := by
      intro a
      have := hg.1 (g⁻¹ a)
      rw [← this]
      show g (g.symm a) ∈ w ↔ _
      simp
    refine ⟨key, fun a ha => ?_⟩
    have hb : g⁻¹ a ∈ w := (key a).2 ha
    have h1 := hg.2 _ hb
    have e : g (g⁻¹ a) = a := by show g (g.symm a) = a; simp
    rw [e, ← Valuation.map_neg] at h1
    simpa using h1

end InertiaGroupClosed

end G
end PadicSections
