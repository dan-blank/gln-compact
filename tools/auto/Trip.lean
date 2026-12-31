/- What the alarm and the audits are worth. Core Lean only. Each theorem is followed by what it does NOT say. -/
namespace Trip

/-! ## (a) Work lost -/
/-- What `jobs` places do in `t` seconds: at most `t` each. `busy i`: seconds place `i` worked between the violation and the stop. -/
theorem lost (busy : List Nat) (t : Nat) (h : ∀ b ∈ busy, b ≤ t) : busy.sum ≤ busy.length * t := by
  induction busy with
  | nil => simp
  | cons b r ih =>
    have h1 := h b (by simp); have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
/-- Seen at the tick after its sign, stopped, plus what was made before and must be made again (`redo`). -/
theorem lost_all (busy : List Nat) (sign tick redo : Nat) (h : ∀ b ∈ busy, b ≤ sign + tick) : busy.sum + redo ≤ busy.length * (sign + tick) + redo :=
  Nat.add_le_add_right (lost busy _ h) redo
-- NOT said: how long a violation goes on before it leaves a sign (`sign`), nor that every violation leaves one.

/-! ## (c) After reuse is switched off -/
/-- Files by number, imports first: the result of file `i` is made from the results before it. -/
def make {R} (f : List R → R) : Nat → List R
  | 0 => []
  | n + 1 => make f n ++ [f (make f n)]
/-- `repair keep old f n`: what is kept stays as it is in the folder, the rest is compiled on what is there then. -/
def repair {R} (keep : Nat → Bool) (old : Nat → R) (f : List R → R) : Nat → List R
  | 0 => []
  | n + 1 => let below := repair keep old f n; below ++ [if keep n then old n else f below]

/-- **Forget what was taken over AND all above it: the end is that of a compile without reuse.** What is kept was compiled in this run on right results only. -/
theorem repair_right {R} (keep : Nat → Bool) (old : Nat → R) (f : List R → R) (n : Nat) (h : ∀ i < n, keep i = true → old i = f (make f i)) :
    repair keep old f n = make f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    simp only [repair, make, ih]
    split
    · rename_i k; rw [h n (Nat.lt_succ_self n) k]
    · rfl
/-- **Only the files taken over is not enough**: 0 was taken over wrongly, 1 was compiled on top of it and is kept; the end is wrong. -/
theorem skipped_only : ∃ (keep : Nat → Bool) (old : Nat → Nat) (f : List Nat → Nat),
    keep 0 = false ∧ old 1 = f [old 0] ∧ repair keep old f 2 ≠ make f 2 :=
  ⟨fun i => i == 1, fun i => if i = 0 then 5 else 6, fun l => l.length + l.sum, by decide, by decide, by decide⟩
-- NOT said: that Lean gives the same result twice for the same input (`f` is a function here), nor that all above is found (import lines are read by our program).
end Trip
#print axioms Trip.lost_all
#print axioms Trip.repair_right
#print axioms Trip.skipped_only
