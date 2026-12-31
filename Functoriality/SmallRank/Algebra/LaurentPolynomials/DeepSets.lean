import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter
noncomputable section
namespace SchurFunctorLifts

def tl {n : ℕ} (w : W (n + 1)) : W n := fun i => w i.succ

@[simp] theorem weightTail_apply {n : ℕ} (w : W (n + 1)) (i : Fin n) : tl w i = w i.succ := rfl

theorem cons_add {n : ℕ} (j : ℤ) (M' : W n) (w : W (n + 1)) :
    (Fin.cons j M' : W (n + 1)) + w = Fin.cons (j + w 0) (M' + tl w) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem eventually_deep_zero {p : W 0 → Prop} : (∀ᶠ M in deep 0, p M) ↔ ∀ M, p M :=
  eventually_top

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

theorem deep_shift_ev {n : ℕ} : ∀ (w : W n) {p : W n → Prop},
    (∀ᶠ M in deep n, p M) → ∀ᶠ M in deep n, p (M + w) := by
  induction n with
  | zero => intro w p h; exact eventually_deep_zero.2 fun M => eventually_deep_zero.1 h _
  | succ n ih =>
    intro w p h
    rw [mem_deep_succ] at h ⊢
    refine (ih (tl w) h).mono fun M' hM' => ?_
    have h2 := (tendsto_atTop_add_const_right atTop (w 0) tendsto_id).eventually hM'
    refine h2.mono fun j hj => ?_
    rw [cons_add]; exact hj

end SchurFunctorLifts
end
end
