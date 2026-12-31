import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter
noncomputable section
namespace SchurFunctorLifts

def tl {n : ℕ} (w : W (n + 1)) : W n := fun i => w i.succ

@[simp] theorem weightTail_apply {n : ℕ} (w : W (n + 1)) (i : Fin n) : tl w i = w i.succ := rfl

theorem mem_deep_succ {n : ℕ} {p : W (n + 1) → Prop} :
    (∀ᶠ M in deep (n + 1), p M) ↔
      ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, p (Fin.cons j M' : W (n + 1)) := Iff.rfl

instance deep_neBot (n : ℕ) : NeBot (deep n) := by
  induction n with
  | zero => exact (inferInstance : NeBot (⊤ : Filter (W 0)))
  | succ n ih =>
    refine ⟨fun h => ?_⟩
    have h1 : ∀ᶠ M in deep (n + 1), False := by rw [h]; exact eventually_bot
    rw [mem_deep_succ] at h1
    have h2 : ∀ᶠ _M' in deep n, False := h1.mono fun _ h => h.exists.elim fun _ h => h
    exact h2.exists.elim fun _ h => h

end SchurFunctorLifts
end
end
