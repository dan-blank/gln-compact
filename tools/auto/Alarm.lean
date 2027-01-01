/- A failed file: is it listed, does somebody hear of it, what does it cost? Core Lean only. Each theorem is followed by what it does NOT say. -/
namespace Alarm

/-! ## (a) Nothing that cannot be right passes for right -/
inductive Out | ok | error | needs | rests
/-- Any number of failures. `imp i`: imports of file `i`; `bad i`: its own text fails on the right files below; `out i`: what the builder writes. The rule of `next_` (build.py, Once.lean), with and without HEADS. -/
structure Run (imp : Nat → List Nat) (bad : Nat → Prop) (out : Nat → Out) : Prop where
  first : ∀ i, ∀ j ∈ imp i, j < i
  well : ∀ i, (∀ j ∈ imp i, out j = .ok) → ¬bad i → out i = .ok
  fault : ∀ i, (∀ j ∈ imp i, out j = .ok) → bad i → out i = .error
  above : ∀ i, ∀ j ∈ imp i, out j ≠ .ok → out i ≠ .ok
/-- `j` is `i` or stands somewhere below it. -/
inductive Below (imp : Nat → List Nat) : Nat → Nat → Prop
  | self (i) : Below imp i i
  | up {j k i} : Below imp j k → k ∈ imp i → Below imp j i

/-- **What is not `ok` has a cause that is listed as `error`**: a file at or below it. So a waiting file never stands alone in the table. -/
theorem cause {imp bad out} (r : Run imp bad out) (i : Nat) : out i ≠ .ok → ∃ j, Below imp j i ∧ bad j ∧ out j = .error := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro h
    by_cases a : ∀ j ∈ imp i, out j = .ok
    · by_cases b : bad i
      · exact ⟨i, .self i, b, r.fault i a b⟩
      · exact absurd (r.well i a b) h
    · have ⟨j, hj⟩ := Classical.not_forall.1 a
      have ⟨m, n⟩ := Classical.not_imp.1 hj
      have ⟨k, bk, x⟩ := ih j (r.first i j m) n
      exact ⟨k, .up bk m, x⟩
/-- **What stands on a failure is never `ok`**, however many there are. -/
theorem never_right {imp bad out} (r : Run imp bad out) {j i : Nat} (b : Below imp j i) (h : bad j) : out i ≠ .ok := by
  induction b with
  | self =>
    intro o
    by_cases a : ∀ k ∈ imp j, out k = .ok
    · rw [r.fault j a h] at o; cases o
    · have ⟨k, hk⟩ := Classical.not_forall.1 a
      have ⟨m, n⟩ := Classical.not_imp.1 hk
      exact r.above j k m n o
  | up _ m ih => exact r.above _ _ m ih
theorem ok_iff {imp bad out} (r : Run imp bad out) (i : Nat) : out i = .ok ↔ ∀ j, Below imp j i → ¬bad j :=
  ⟨fun o _ b h => never_right r b h o, fun h => Classical.byContradiction fun n => have ⟨j, b, x, _⟩ := cause r i n; h j b x⟩
-- NOT said: that Lean notices every fault (`bad` is its verdict), that the import lines were read rightly, or that LIST has every file.

/-! ## (b) Somebody hears of it -/
/-- The alarm looks at least every `P` seconds up to `D`; the builder shows a failure at most `B` after it, and it STAYS shown. Then a look sees it within `B + P`. -/
theorem told {X} (look : Nat → Nat) (shown : X → Nat → Prop) (at_ : X → Nat) (B P D : Nat) (lives : ∀ t ≤ D, ∃ n, t ≤ look n ∧ look n ≤ t + P)
    (shows : ∀ x t, at_ x + B ≤ t → shown x t) (x : X) (h : at_ x + B ≤ D) : ∃ n, shown x (look n) ∧ look n ≤ at_ x + B + P :=
  have ⟨n, a, b⟩ := lives _ h; ⟨n, shows x _ a, b⟩
/-- **It must stay shown after the end.** Until today a builder that was over counted as "nothing wrong": a failure at 95 with the end at 96 is seen by no look at 0, 30, 60, .. -/
theorem end_hides : ∃ (at_ fin : Nat), at_ < fin ∧ ∀ n, ¬(at_ ≤ 30 * n ∧ 30 * n < fin) := ⟨95, 96, by omega, by omega⟩
/-- **What was told must be kept with the run it was told of.** Kept under the file alone, the same failure in run 2 is no news. -/
theorem told_before : ∃ (kept : List Nat) (new : Nat × Nat), (new.1 ∈ kept) ∧ ¬(new ∈ ([(7, 1)] : List (Nat × Nat))) := ⟨[7], (7, 2), by decide, by decide⟩

/-- **Who watches the watcher: the builder.** While it works it asks at least every `Q` seconds: is there a failure older than `S` that nobody heard of? Then it stops. So a run that still works
`S + Q` after a failure was heard. Nothing is assumed of the alarm; and a dead builder does no harm, for it does no more work. -/
theorem heard_or_stopped {X} (works : Nat → Prop) (heard : X → Nat → Prop) (at_ : X → Nat) (S Q : Nat)
    (asks : ∀ t, works t → ∃ u ≤ t, t ≤ u + Q ∧ ∀ x, at_ x + S ≤ u → heard x u) (x : X) (t : Nat) (w : works t) (h : at_ x + S + Q ≤ t) : ∃ u ≤ t, heard x u :=
  have ⟨u, a, b, c⟩ := asks t w; ⟨u, a, c x (by omega)⟩
/-- **A sign of life alone is not enough**: an alarm that says at every moment that it lives, and never tells anything. -/
theorem alive_is_not_heard : ∃ (alive heard : Nat → Prop), (∀ t, alive t) ∧ ∀ t, ¬heard t := ⟨fun _ => True, fun _ => False, fun _ => trivial, fun _ h => h⟩
-- NOT said: that who heard it understood it. `heard` in the program: `auto watch` told it, ended, and was STARTED AGAIN; a loop that starts it again by itself would break that.

/-! ## (c) What failures cost, and the best order -/
/-- Work done (`true`: good, `false`: rests on a failed file and must be done again) in the first `n` units. -/
def lost (l : List Bool) (n : Nat) : Nat := (l.take n).count false
theorem count_both (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b r ih => cases b <;> simp <;> omega
/-- No order loses less than what goes beyond the good work. -/
theorem lost_least (l : List Bool) (n : Nat) (h : n ≤ l.length) : n - l.count true ≤ lost l n := by
  have a := count_both (l.take n)
  have b : (l.take n).count true ≤ l.count true := (List.take_sublist n l).count_le true
  have c : (l.take n).length = n := by simp; omega
  unfold lost; omega
/-- **Good work first reaches that bound at every moment**, so whenever the run is stopped no order has lost less. -/
theorem good_first (g b n : Nat) (h : n ≤ g + b) : lost (List.replicate g true ++ List.replicate b false) n = n - g := by
  unfold lost
  rw [List.take_append, List.count_append]
  simp [List.count_replicate]; omega
/-- In another order all the work may be lost: 3 bad ones first. -/
theorem bad_first : lost [false, false, false, true, true, true] 3 = 3 ∧ lost [true, true, true, false, false, false] 3 = 0 := by decide

/-- Every file comes after its imports. -/
def Fits (imp : Nat → List Nat) (seen : Nat → Prop) : List Nat → Prop
  | [] => True
  | i :: r => (∀ j ∈ imp i, seen j) ∧ Fits imp (fun x => x = i ∨ seen x) r
theorem Fits.more {imp} : ∀ {l : List Nat} {s t : Nat → Prop}, (∀ x, s x → t x) → Fits imp s l → Fits imp t l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨a, b⟩ => ⟨fun j m => h j (a j m), Fits.more (fun x hx => hx.imp id (h x)) b⟩
theorem fits_append {imp} : ∀ {l r : List Nat} {s : Nat → Prop}, Fits imp s l → Fits imp (fun x => x ∈ l ∨ s x) r → Fits imp s (l ++ r)
  | [], _, _, _, b => b.more fun _ h => h.elim (nomatch ·) id
  | i :: l, _, _, ⟨a, h⟩, b => ⟨a, fits_append h (b.more fun x hx => by
      rcases hx with h | h
      · rcases List.mem_cons.1 h with h | h
        · exact .inr (.inl h)
        · exact .inl h
      · exact .inr (.inr h))⟩
/-- **That order is always possible**: a good file imports good files only, so the good ones first and then the others still has imports first. -/
theorem good_first_fits {imp : Nat → List Nat} (good : Nat → Bool) (closed : ∀ i, good i = true → ∀ j ∈ imp i, good j = true) :
    ∀ (l : List Nat) (s : Nat → Prop), Fits imp s l → Fits imp s (l.filter good ++ l.filter (!good ·)) := by
  have one : ∀ (l : List Nat) (s t : Nat → Prop), (∀ x, s x → good x = true → t x) → Fits imp s l → Fits imp t (l.filter good) := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons i r ih =>
      intro s t h ⟨a, b⟩
      by_cases g : good i = true
      · rw [List.filter_cons_of_pos g]
        exact ⟨fun j m => h j (a j m) (closed i g j m), ih _ _ (fun x hx gx => hx.imp id fun y => h x y gx) b⟩
      · rw [List.filter_cons_of_neg g]
        exact ih _ _ (fun x hx gx => hx.elim (fun e => absurd (e ▸ gx) g) fun y => h x y gx) b
  have two : ∀ (l : List Nat) (s t : Nat → Prop), (∀ x, s x → t x) → (∀ x ∈ l, good x = true → t x) → Fits imp s l → Fits imp t (l.filter (!good ·)) := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons i r ih =>
      intro s t h k ⟨a, b⟩
      by_cases g : good i = true
      · rw [List.filter_cons_of_neg (by simp [g])]
        exact ih _ _ (fun x hx => hx.elim (fun e => e ▸ k i (by simp) g) (h x)) (fun x m => k x (by simp [m])) b
      · rw [List.filter_cons_of_pos (by simp [g])]
        exact ⟨fun j m => h j (a j m), ih _ _ (fun x hx => hx.imp id (h x)) (fun x m gx => .inr (k x (by simp [m]) gx)) b⟩
  intro l s h
  exact fits_append (one l s s (fun _ a _ => a) h) (two l s _ (fun _ a => .inr a) (fun x m g => .inl (List.mem_filter.2 ⟨m, g⟩)) h)

/-- **`k` failures cost at most the sum of what stands above each** (less where they share). `above f i`: file `i` stands on failure `f`. -/
theorem lost_by (cost : Nat → Nat) (above : Nat → Nat → Bool) (files : List Nat) (fs : List Nat) :
    ((files.filter fun i => fs.any (above · i)).map cost).sum ≤ (fs.map fun f => ((files.filter (above f)).map cost).sum).sum := by
  induction files with
  | nil => simp
  | cons i r ih =>
    have split : ∀ fs : List Nat, (fs.map fun f => (((i :: r).filter (above f)).map cost).sum).sum
        = (fs.map fun f => ((r.filter (above f)).map cost).sum).sum + (fs.map fun f => if above f i then cost i else 0).sum := by
      intro fs
      induction fs with
      | nil => rfl
      | cons f t h => simp only [List.map_cons, List.sum_cons, h]; by_cases a : above f i = true <;> simp [a] <;> omega
    have some : (if fs.any (above · i) then cost i else 0) ≤ (fs.map fun f => if above f i then cost i else 0).sum := by
      clear split ih
      induction fs with
      | nil => simp
      | cons f t h => simp only [List.any_cons, List.map_cons, List.sum_cons]; by_cases a : above f i = true <;> simp [a] at h ⊢ <;> omega
    rw [split]
    by_cases a : fs.any (above · i) = true
    · rw [List.filter_cons_of_pos (p := fun i => fs.any (above · i)) a]; simp only [List.map_cons, List.sum_cons]; simp only [a, ↓reduceIte] at some; omega
    · rw [List.filter_cons_of_neg (p := fun i => fs.any (above · i)) a]; omega
-- NOT said: that the time by the clock is least (a long chain may have to begin early), nor what is lost by a fault that shows only later (a wrong rule: `lost_all` in Trip.lean, and its note).

/-! ## (d) When to stop -/
/-- The rule of `auto trip`, as a straight line, in failures per `M` files: stop when more than `a` and more than `r` per `M` files have failed. -/
def Stop (M a r k n : Nat) : Prop := a * M + r * n < k * M
/-- **A run as good as the rehearsal is never stopped**, however long it is. -/
theorem no_false_stop {M a r k n : Nat} (h : k * M ≤ r * n) : ¬Stop M a r k n := by unfold Stop; omega
/-- **A run with a higher rate `q` is stopped**, at the latest after `a * M / (q - r)` files. -/
theorem stops {M a r q k n : Nat} (h : q * n ≤ k * M) (e : a * M + r * n < q * n) : Stop M a r k n := Nat.lt_of_lt_of_le e h
-- NOT said: that the rehearsal's rate is the one of the big run; that is only counted, with a margin (report).
end Alarm
#print axioms Alarm.ok_iff
#print axioms Alarm.heard_or_stopped
#print axioms Alarm.good_first
#print axioms Alarm.good_first_fits
#print axioms Alarm.lost_by
