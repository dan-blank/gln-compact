import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.TwoForms
import AnabelianGeometry.Foundations.Curves.CartierProductFamily.GaloisActionForms

noncomputable section

open Classical

namespace PadicSections.G.CartierImageStabilization

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem stab {Ω M : Type} [Field Ω] [AddCommGroup M] [Module Ω M] (A : Submodule Ω M)
    [FiniteDimensional Ω A] (S : ℕ → Submodule Ω M) (hS : ∀ e, S (e + 1) ≤ S e) (hA : ∀ e, S e ≤ A) :
    ∃ E, ∀ e ≥ E, S e = S E := by
  have hanti : Antitone S := antitone_nat_of_succ_le hS
  have hfin : ∀ e, FiniteDimensional Ω (S e) := fun e => Submodule.finiteDimensional_of_le (hA e)
  obtain ⟨E, hE⟩ : ∃ E, ∀ e, Module.finrank Ω (S E) ≤ Module.finrank Ω (S e) := by
    let f : ℕ → ℕ := fun e => Module.finrank Ω (S e)
    obtain ⟨E, hE⟩ := Nat.sInf_mem (⟨f 0, 0, rfl⟩ : (Set.range f).Nonempty)
    exact ⟨E, fun e => by
      have : sInf (Set.range f) ≤ f e := Nat.sInf_le ⟨e, rfl⟩
      show f E ≤ f e
      rw [hE]; exact this⟩
  refine ⟨E, fun e he => ?_⟩
  exact Submodule.eq_of_le_of_finrank_le (hanti he) (hE e)

end PadicSections.G.CartierImageStabilization
