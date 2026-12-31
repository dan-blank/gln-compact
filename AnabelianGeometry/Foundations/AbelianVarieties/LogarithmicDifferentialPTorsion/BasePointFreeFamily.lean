import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.TwistedDerivativeBound

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace BasisFromSpanningSet

theorem basis_in {Ω F : Type} [Field Ω] [AddCommGroup F] [Module Ω F] (W : Submodule Ω F)
    [FiniteDimensional Ω W] (S : Set F) (hS : W = Submodule.span Ω S) (n : ℕ)
    (hn : Module.finrank Ω W = n) :
    ∃ h : Fin n → F, (∀ q, h q ∈ S) ∧ LinearIndependent Ω h ∧ Submodule.span Ω (Set.range h) = W := by
  obtain ⟨b, hbS, hsp, hli⟩ := exists_linearIndependent Ω S
  have hr : Module.rank Ω (Submodule.span Ω b) = Cardinal.mk b := rank_span_set hli
  rw [hsp, ← hS, ← Module.finrank_eq_rank, hn] at hr
  obtain ⟨e⟩ := Cardinal.eq.1 (hr.symm.trans (Cardinal.mk_fin n).symm)
  refine ⟨fun q => (e.symm q : F), fun q => hbS (e.symm q).2, hli.comp e.symm e.symm.injective, ?_⟩
  have : Set.range (fun q => (e.symm q : F)) = b := by
    ext x; constructor
    · rintro ⟨q, rfl⟩; exact (e.symm q).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  rw [this, hsp, ← hS]

end BasisFromSpanningSet

end PadicSections.G.Mv
