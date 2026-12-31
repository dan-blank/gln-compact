import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter
noncomputable section
namespace SchurFunctorLifts

def tl {n : ℕ} (w : W (n + 1)) : W n := fun i => w i.succ

@[simp] theorem weightTail_apply {n : ℕ} (w : W (n + 1)) (i : Fin n) : tl w i = w i.succ := rfl

theorem cons_weightTail {n : ℕ} (w : W (n + 1)) : (Fin.cons (w 0) (tl w) : W (n + 1)) = w := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem cons_add {n : ℕ} (j : ℤ) (M' : W n) (w : W (n + 1)) :
    (Fin.cons j M' : W (n + 1)) + w = Fin.cons (j + w 0) (M' + tl w) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem cons_add_unitWeight_zero {n : ℕ} (j : ℤ) (M' : W n) :
    (Fin.cons j M' : W (n + 1)) + er (0 : Fin (n + 1)) = Fin.cons (j + 1) M' := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [er]

theorem cons_add_unitWeight_succ {n : ℕ} (j : ℤ) (M' : W n) (r : Fin n) :
    (Fin.cons j M' : W (n + 1)) + er r.succ = Fin.cons j (M' + er r) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [er, Pi.single_apply]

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
section
open Filter
noncomputable section
namespace SchurFunctorLifts

theorem ray_const {a x y : ℤ} {q : ℤ → Prop} (hs : ∀ j, a ≤ j → (q j ↔ q (j + 1)))
    (hx : a ≤ x) (hy : a ≤ y) : q x ↔ q y := by
  have h1 : ∀ j, a ≤ j → (q a ↔ q j) := by
    intro j hj
    induction j, hj using Int.le_induction with
    | base => exact Iff.rfl
    | succ j hj ih => exact ih.trans (hs j hj)
  exact (h1 x hx).symm.trans (h1 y hy)

theorem deep_conn {n : ℕ} : ∀ {p : W n → Prop}, (∀ᶠ M in deep n, p M) →
    ∃ D : Set (W n), D ∈ deep n ∧ (∀ M ∈ D, p M) ∧
      ∀ (q : W n → Prop), ∀ M₀ ∈ D, q M₀ →
        (∀ M ∈ D, ∀ r, M + er r ∈ D → (q M ↔ q (M + er r))) → ∀ M ∈ D, q M := by
  induction n with
  | zero =>
    intro p h
    refine ⟨Set.univ, univ_mem, fun M _ => eventually_deep_zero.1 h M, ?_⟩
    intro q M₀ _ h0 _ M _
    rwa [Subsingleton.elim M M₀]
  | succ n ih =>
    intro p h
    rw [mem_deep_succ] at h
    obtain ⟨D', hD', hp, hc⟩ := ih h
    have h0 : ∀ M' : W n, ∃ a : ℤ, M' ∈ D' → ∀ j, a ≤ j → p (Fin.cons j M' : W (n + 1)) := by
      intro M'
      by_cases hq : M' ∈ D'
      · obtain ⟨a, ha⟩ := eventually_atTop.1 (hp M' hq)
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose k hk using h0
    let D : Set (W (n + 1)) := {M | tl M ∈ D' ∧ k (tl M) ≤ M 0}
    have mem : ∀ (j : ℤ) (M' : W n), (Fin.cons j M' : W (n + 1)) ∈ D ↔ M' ∈ D' ∧ k M' ≤ j := by
      intro j M'
      have : tl (Fin.cons j M' : W (n + 1)) = M' := funext fun i => by simp
      simp [D, this]
    refine ⟨D, ?_, ?_, ?_⟩
    · change ∀ᶠ M in deep (n + 1), M ∈ D
      rw [mem_deep_succ]
      filter_upwards [hD'] with M' hM'
      filter_upwards [eventually_ge_atTop (k M')] with j hj
      exact (mem j M').2 ⟨hM', hj⟩
    · intro M hM
      have := hk (tl M) hM.1 (M 0) hM.2
      rwa [cons_weightTail] at this
    · intro q M₀ hM₀ hq0 hs M hM
      have fib : ∀ (M' : W n), M' ∈ D' → ∀ x y, k M' ≤ x → k M' ≤ y →
          (q (Fin.cons x M' : W (n + 1)) ↔ q (Fin.cons y M' : W (n + 1))) := by
        intro M' hM' x y hx hy
        refine ray_const (q := fun j => q (Fin.cons j M' : W (n + 1))) (a := k M') ?_ hx hy
        intro j hj
        have h1 := hs _ ((mem j M').2 ⟨hM', hj⟩) 0
        rw [cons_add_unitWeight_zero] at h1
        exact h1 ((mem _ M').2 ⟨hM', by omega⟩)
      have hall := hc (fun M' => ∀ j, k M' ≤ j → q (Fin.cons j M' : W (n + 1))) (tl M₀) hM₀.1
        (fun j hj => by
          have := (fib _ hM₀.1 _ _ hM₀.2 hj).1 (by rwa [cons_weightTail])
          exact this)
        (fun M' hM' r hM'r => by
          have hx := le_max_left (k M') (k (M' + er r))
          have hy := le_max_right (k M') (k (M' + er r))
          have h1 := hs _ ((mem _ M').2 ⟨hM', hx⟩) r.succ
          rw [cons_add_unitWeight_succ] at h1
          have h2 := h1 ((mem _ _).2 ⟨hM'r, hy⟩)
          constructor
          · intro h j hj
            exact (fib _ hM'r _ _ hy hj).1 (h2.1 (h _ hx))
          · intro h j hj
            exact (fib _ hM' _ _ hx hj).1 (h2.2 (h _ hy)))
      have := hall (tl M) hM.1 (M 0) hM.2
      rwa [cons_weightTail] at this

end SchurFunctorLifts
end
end
