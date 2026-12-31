import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Topology
section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
theorem fg_st (t : Ω) : IsOpen {s : Ω ≃ₐ[L] Ω | s t = t} := stabilizer_isOpen_of_isIntegral t
theorem mem_nhds_one_iff_exists_finset_fixing (N : Set (Ω ≃ₐ[L] Ω)) : N ∈ 𝓝 1 ↔ ∃ T : Finset Ω, ∀ s : Ω ≃ₐ[L] Ω, (∀ t ∈ T, s t = t) → s ∈ N := by
  constructor
  · intro h
    obtain ⟨E, hE, hN⟩ := (krullTopology_mem_nhds_one_iff L Ω N).1 h
    classical
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := L) (M := E)
    refine ⟨T.image (↑), fun s hs => hN ?_⟩
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have : (⟨x, hx⟩ : E) ∈ Submodule.span L (T : Set E) := hT ▸ Submodule.mem_top
    have h2 : Submodule.span L (T : Set E) ≤ LinearMap.eqLocus (s.toLinearMap.comp E.val.toLinearMap) E.val.toLinearMap :=
      Submodule.span_le.2 fun y hy => hs y (Finset.mem_image_of_mem _ hy)
    exact h2 this
  · rintro ⟨T, hT⟩
    refine Filter.mem_of_superset ((isOpen_biInter_finset (s := T) fun t _ => fg_st (L := L) t).mem_nhds (by simp)) fun s hs => hT s ?_
    simpa using hs
end
end ProPGrothendieck.MarkedExtensions₂
