module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound

@[expose] public section

namespace AbcNumberFields.V.EffectiveHeightInequalities
variable {G G' : ℕ → ℕ}

namespace Good

theorem add_two_le (h : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lt (h : Good G) (b : ℕ) : b < G b := by have := h.add_two_le b; omega

theorem add_le_iterate (h : Good G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.lt (G^[i] b); omega

theorem le_iterate (h : Good G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.add_le_iterate i b)

theorem iterate_le (h : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_iterate k b'))

theorem up (h : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.iterate_le hij le_rfl)

theorem pow_add_two_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem pow_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.pow_add_two_le (by omega) (by omega)

theorem thousand_le (h : Good G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.pow_add_two_le (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.pow_add_two_le (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem iterate (h : Good G) {i : ℕ} (hi : 0 < i) : Good G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.iterate_le (i := 1) hi le_rfl)⟩

theorem iterate_le_jump (h : Good G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b := h.iterate_le hn le_rfl

theorem level_le_jump (h : Good G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.iterate_le_jump (h.up (h.pow_le (le_trans (by norm_num) (h.thousand_le b))
    (le_trans (by omega) (h.thousand_le b))) (by norm_num))

theorem le_jump (h : Good G) (b : ℕ) : G b ≤ jump G b := h.level_le_jump (i := 0) (by norm_num) b

theorem jump (h : Good G) : Good (jump G) :=
  ⟨fun _ _ hb => h.iterate_le (h.iterate_le le_rfl hb) hb, fun b => (h.2 b).trans (h.le_jump b)⟩

theorem jumps (h : Good G) (i : ℕ) : Good (EffectiveHeightInequalities.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump

theorem jumps_le (h : Good G) (i j b : ℕ) : EffectiveHeightInequalities.jump^[i] G b ≤ EffectiveHeightInequalities.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.jumps _).le_jump b)

end Good

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem Jump.lift {i : ℕ} (h : Jump (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.level_le_jump (i := 1) (by norm_num) b).trans
    ((h.1.jumps_le 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end AbcNumberFields.V.EffectiveHeightInequalities
