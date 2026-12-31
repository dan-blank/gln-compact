import AlgebraicGeometry.BlowUps.BlowupCharts

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace BlowUps

variable {W W' W'' : Scheme.{u}}

lemma iso_stalk (c : W' ⟶ W) {V : W.Opens} [IsIso (c ∣_ V)] {p : W'} (hp : c p ∈ V) :
    IsIso (c.stalkMap p) := by
  have H : ∀ x : (c ⁻¹ᵁ V).toScheme, IsIso ((c ∣_ V).stalkMap x) := fun x => inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictStalkMap c V ⟨p, hp⟩)).1 (H _)

end BlowUps
