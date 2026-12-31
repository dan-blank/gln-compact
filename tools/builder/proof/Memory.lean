/-! Three forms of remembering: hints that are checked, little room first, and what a hint does to the notes. Core Lean only. -/
namespace Memo3
/-! ## Hints: whatever the memory holds -/
section
variable {Q A : Type} (Right : Q → A → Prop) (check : Q → A → Bool) (search : Q → Option A) (hint : Q → Option A)
/-- use the hint if the check accepts it, else search -/
def ask (q : Q) : Option A := match hint q with
  | some a => if check q a then some a else search q
  | none => search q
theorem hint_right (hc : ∀ q a, check q a = true → Right q a) (hs : ∀ q a, search q = some a → Right q a) (q : Q) (a : A) (h : ask check search hint q = some a) : Right q a := by
  unfold ask at h; split at h
  · split at h
    · next c => cases h; exact hc _ _ c
    · exact hs _ _ h
  · exact hs _ _ h
/-- where the search answers, there is an answer with hints too -/
theorem hint_answers (q : Q) (h : (search q).isSome) : (ask check search hint q).isSome := by
  unfold ask; split
  · split <;> simp [h]
  · exact h
/-- so where it fails with hints it had failed without -/
theorem hint_fails (q : Q) (h : ask check search hint q = none) : search q = none := by
  cases e : search q with
  | none => rfl
  | some a => have := hint_answers check search hint q (by simp [e]); simp [h] at this
/-- WHICH answer: only equal in the sense in which right answers of one question are equal (`E`: provably, or by unfolding all) -/
theorem hint_which (E : A → A → Prop) (hc : ∀ q a, check q a = true → Right q a) (hs : ∀ q a, search q = some a → Right q a) (canon : ∀ q a b, Right q a → Right q b → E a b)
    (q : Q) (a b : A) (h : ask check search hint q = some a) (h' : search q = some b) : E a b :=
  canon q a b (hint_right Right check search hint hc hs q a h) (hs q b h')
/-- and no more: a checked hint can give another answer than the search -/
theorem hint_other : ∃ (check : Unit → Bool → Bool) (search hint : Unit → Option Bool), ask check search hint () ≠ search () :=
  ⟨fun _ _ => true, fun _ => some true, fun _ => some false, by decide⟩
/-- a hint also answers where the search finds nothing (a proof that the official Lean then rejects) -/
theorem hint_too_much : ∃ (check : Unit → Bool → Bool) (search hint : Unit → Option Bool), search () = none ∧ (ask check search hint ()).isSome :=
  ⟨fun _ _ => true, fun _ => none, fun _ => some false, by decide⟩

/-! time: `s` of the search, `c` of the check, of one question -/
variable (s c : Q → Nat)
def time (q : Q) : Nat := match hint q with | some a => c q + (if check q a then 0 else s q) | none => s q
theorem time_le (q : Q) : time check hint s c q ≤ s q + c q := by unfold time; split <;> (try split) <;> omega
/-- over a file never more than all checks are lost -/
theorem file_time_le (l : List Q) : (l.map (time check hint s c)).sum ≤ (l.map s).sum + (l.map c).sum := by
  induction l with
  | nil => simp
  | cons q l ih => have := time_le check hint s c q; simp only [List.map_cons, List.sum_cons]; omega
/-- if a check may cost at most the k-th part of the search it stands for, at most the k-th part is lost -/
theorem file_time_part (k : Nat) (l : List Q) (h : ∀ q ∈ l, k * c q ≤ s q) : k * (l.map (time check hint s c)).sum ≤ (k + 1) * (l.map s).sum := by
  have a := file_time_le check hint s c l
  have b : k * (l.map c).sum ≤ (l.map s).sum := by
    clear a; induction l with
    | nil => simp
    | cons q l ih => have := h q (by simp); have := ih fun x hx => h x (by simp [hx]); simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
  have := Nat.mul_le_mul_left k a
  rw [Nat.mul_add] at this; rw [Nat.add_mul, Nat.one_mul]; omega
end

/-! ## Little room first -/
/-- a search: it reads cells, and at places it needs room (depth of recursion) -/
inductive Prog (T V R : Type) where
  | done (r : R)
  | ask (t : T) (k : V → Prog T V R)
  | room (d : Nat) (p : Prog T V R)
variable {T V R : Type}
/-- none: stopped, not enough room -/
def run (w : T → V) (n : Nat) : Prog T V R → Option (R × List T)
  | .done r => some (r, [])
  | .ask t k => (run w n (k (w t))).map fun x => (x.1, t :: x.2)
  | .room d p => if d ≤ n then run w n p else none
theorem run_mono (w : T → V) (l n : Nat) (h : l ≤ n) (p : Prog T V R) (x) (e : run w l p = some x) : run w n p = some x := by
  induction p generalizing x with
  | done r => exact e
  | ask t k ih =>
    simp only [run, Option.map_eq_some_iff] at e ⊢
    obtain ⟨y, hy, rfl⟩ := e
    exact ⟨y, ih _ _ hy, rfl⟩
  | room d p ih =>
    simp only [run] at e ⊢
    split at e
    · rw [if_pos (by omega)]; exact ih _ e
    · cases e
/-- first with `l`, at a stop with all the room there is -/
def shallow (w : T → V) (l n : Nat) (p : Prog T V R) : Option (R × List T) := if l ≤ n then (run w l p).or (run w n p) else run w n p
/-- the same outcome (answer, notes, or stop) as the plain search -/
theorem shallow_same (w : T → V) (l n : Nat) (p : Prog T V R) : shallow w l n p = run w n p := by
  unfold shallow; split
  · next h => cases e : run w l p with
    | none => simp
    | some x => simp [run_mono w l n h p x e]
  · rfl
/-- **an answer found with room `l` is the one of every later place with at least that room**, in every world that agrees on what was asked -/
theorem keep (w w' : T → V) (l n : Nat) (h : l ≤ n) (p : Prog T V R) (x) (e : run w l p = some x) (a : ∀ t ∈ x.2, w t = w' t) : run w' n p = some x := by
  induction p generalizing x with
  | done r => exact e
  | ask t k ih =>
    simp only [run, Option.map_eq_some_iff] at e ⊢
    obtain ⟨y, hy, rfl⟩ := e
    have : w t = w' t := a t (by simp)
    exact ⟨y, this ▸ ih _ _ hy fun t ht => a t (by simp [ht]), rfl⟩
  | room d p ih =>
    simp only [run] at e ⊢
    split at e
    · rw [if_pos (by omega)]; exact ih _ e a
    · cases e

/-! ## Notes of a hint -/
/-- **a hint that brings the cells its search asked, each checked to be as it was then, gives answer AND notes of the plain search** (`keep`); a hint checked only by its type does not: -/
theorem typed_hint_loses_notes : ∃ (p : Prog Nat Nat Nat) (w : Nat → Nat), (run w 0 p).map (·.2) = some [7] ∧ (run w 0 p).map (·.2) ≠ some [] := ⟨.ask 7 .done, id, by decide, by decide⟩

/-! ## What comes after the search (p5)
A search also takes fresh names from a counter, and what comes after reads that counter. `keep` says nothing about it: that was the missing condition. -/
/-- what a search leaves: answer, notes, how many names it took -/
structure Out (T R : Type) where
  ans : R
  notes : List T
  names : Nat
/-- a file from one question on: the search begins at counter `c`; `rest` is the notes of all that follows, from the answer and the counter -/
def plain (search : Nat → Out T R) (rest : R → Nat → List T) (c : Nat) : List T := (search c).notes ++ rest (search c).ans (c + (search c).names)
/-- with the memory: `o` was found before; `charge` is what the counter is moved by -/
def memo (o : Out T R) (charge : Nat) (rest : R → Nat → List T) (c : Nat) : List T := rest o.ans (c + charge)
/-- **if the search gives the same from every counter (`steady`), and the counter is charged what the search took, no note of the file is lost**: `before` has the notes of the first search -/
theorem charged_keeps_notes (search : Nat → Out T R) (rest : R → Nat → List T) (c₀ c : Nat) (steady : search c = search c₀) (before : List T) (h : ∀ t ∈ (search c₀).notes, t ∈ before) (t : T) :
    t ∈ before ++ plain search rest c ↔ t ∈ before ++ memo (search c₀) (search c₀).names rest c := by
  simp only [plain, memo, steady, List.mem_append]
  constructor
  · rintro (a | a | a)
    · exact .inl a
    · exact .inl (h t a)
    · exact .inr a
  · rintro (a | a)
    · exact .inl a
    · exact .inr (.inr a)
/-- not charged (p4), a note can be lost although answer and notes of the search are right -/
theorem uncharged_loses : ∃ (o : Out Nat Nat) (rest : Nat → Nat → List Nat), 5 ∈ plain (fun _ => o) rest 0 ∧ 5 ∉ o.notes ++ memo o 0 rest 0 :=
  ⟨⟨0, [], 1⟩, fun _ c => if c = 1 then [5] else [], by decide, by decide⟩
/-- `steady` fails when the first search found colder caches and took more names: then the notes are those of the file as compiled WITH the memory, no longer the plain ones. They serve `reuse` all the same:
a compile is a program that reads cells (`Prog`); one that agrees on all it asked gives the same outcome and the same notes. The worker must only be such a program: nothing outside the file may steer it (p4's watch did). -/
theorem reuse_right (w w' : T → V) (n : Nat) (file : Prog T V R) (x) (e : run w n file = some x) (a : ∀ t ∈ x.2, w t = w' t) : run w' n file = some x := keep w w' n n (Nat.le_refl n) file x e a
end Memo3
#print axioms Memo3.charged_keeps_notes
#print axioms Memo3.uncharged_loses
#print axioms Memo3.reuse_right
#print axioms Memo3.keep
#print axioms Memo3.shallow_same
#print axioms Memo3.hint_which
#print axioms Memo3.file_time_part
