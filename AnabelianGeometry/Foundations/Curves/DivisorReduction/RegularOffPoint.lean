import Mathlib
import AnabelianGeometry.Foundations.Curves.DivisorReduction.IntegralCoefficients
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_linearIndependent_mem_span_range_eq {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (S : Set F)
    (W : Submodule Ω F) [FiniteDimensional Ω W] (hsp : W = Submodule.span Ω S) (hS : S ⊆ W) :
    ∃ (n : ℕ) (e : Fin n → F), (∀ i, e i ∈ S) ∧ LinearIndependent Ω e ∧
      Submodule.span Ω (Set.range e) = W := by
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent Ω S
  let f : b → W := fun x => ⟨x, hS (hbS x.2)⟩
  have hf : LinearIndependent Ω f := by
    apply LinearIndependent.of_comp W.subtype
    exact hli
  haveI : Finite b := hf.finite
  let eq := Finite.equivFin b
  refine ⟨Nat.card b, fun i => (eq.symm i : F), fun i => hbS (eq.symm i).2,
    hli.comp _ eq.symm.injective, ?_⟩
  have hr : Set.range (fun i => (eq.symm i : F)) = b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (eq.symm i).2
    · intro hy; exact ⟨eq ⟨y, hy⟩, by show ((eq.symm (eq ⟨y, hy⟩) : b) : F) = y; rw [Equiv.symm_apply_apply]⟩
  rw [hr, hspan, hsp]

end PadicSections.G.ThetaVarieties
