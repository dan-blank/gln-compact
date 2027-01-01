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
/-- **an answer found with room `l` is the one of every later place with at least that room**, in every world that agrees on what was asked
The notes are a certificate for the answer: S. Jukna, Boolean Function Complexity, 2012, section 14.3, as stated in CSLib (IsCertificate), https://github.com/leanprover/cslib. -/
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
/-! ## Company: many files in one process, one step of any of them at a time -/
section
variable {F S : Type} [DecidableEq F] (step : F → S → S)
/-- a step of `f` reads and changes only what is kept under `f` (`files` in Memo.lean) -/
def at_ (f : F) (m : F → S) : F → S := fun g => if g = f then step f (m f) else m g
def go : List F → (F → S) → F → S | [], m => m | f :: l, m => go l (at_ step f m)
def times (g : S → S) : Nat → S → S | 0, s => s | n + 1, s => times g n (g s)
/-- whatever runs beside it and in whatever order: a file comes to where its own steps bring it -/
theorem alone (f : F) (l : List F) (m : F → S) : go step l m f = times (step f) (l.count f) (m f) := by
  induction l generalizing m with
  | nil => rfl
  | cons g l ih => by_cases h : g = f
                   · subst h; simp [go, ih, at_, times]
                   · simp [go, ih, at_, h, Ne.symm h]
theorem company (f : F) (l l' : List F) (m m' : F → S) (h : l.count f = l'.count f) (hm : m f = m' f) : go step l m f = go step l' m' f := by rw [alone, alone, h, hm]
/-- a search made only to compare, all it did put back: the watch changes no step, whichever hits it takes (`aside`; that Lean's state is put back in full is tested, not proved) -/
theorem watch_free (w : F → S → Bool) (look : S → S × S) (f : F) (l : List F) (m : F → S) : go (fun f s => step f (if w f s then ((look s).1, s).2 else s)) l m f = go step l m f := by simp
/-- one count for all files: two files, the same steps of each, another order, another result -/
def shared : List Bool → Nat → (Bool → List Nat) → Bool → List Nat | [], _, m => m | f :: l, k, m => shared l (k + 1) (fun g => if g = f then k % 2 :: m g else m g)
theorem shared_count_fails : ∃ l l' : List Bool, (∀ f, l.count f = l'.count f) ∧ shared l 0 (fun _ => []) true ≠ shared l' 0 (fun _ => []) true := ⟨[true, false], [false, true], by decide, by decide⟩
end

/-! ## A remembered answer and a fresh one (memo7)
An answer is stored with its locals as numbers: their places in the list `xs` of the locals of the question and of the local instances its search asked for. Used again, the numbers become the locals of today. -/
inductive Tm where
  | loc (x : Nat) | num (i : Nat) | con (c : Nat) | app (f a : Tm)
  deriving DecidableEq
namespace Tm
/-- to store: a local becomes its place in `xs` -/
def shut (xs : List Nat) : Tm → Tm
  | loc x => match xs.idxOf? x with | some i => num i | none => loc x
  | app f a => app (shut xs f) (shut xs a)
  | t => t
/-- to use: a number becomes the local at this place -/
def open_ (xs : List Nat) : Tm → Tm
  | num i => match xs[i]? with | some x => loc x | none => num i
  | app f a => app (open_ xs f) (open_ xs a)
  | t => t
/-- other locals -/
def ren (r : Nat → Nat) : Tm → Tm
  | loc x => loc (r x)
  | app f a => app (ren r f) (ren r a)
  | t => t
/-- a term of Lean outside the memory: no numbers, and all its locals are in `xs` (`toStore` refuses others) -/
def In (xs : List Nat) : Tm → Prop
  | loc x => x ∈ xs
  | num _ => False
  | con _ => True
  | app f a => In xs f ∧ In xs a
/-- This is open_close_var of A. Charguéraud, The Locally Nameless Representation, https://www.chargueraud.org/research/2009/ln/main.pdf, for a list of names. -/
theorem open_shut (r : Nat → Nat) (xs : List Nat) (t : Tm) (h : In xs t) : open_ (xs.map r) (shut xs t) = ren r t := by
  induction t with
  | loc x =>
    simp only [In] at h
    cases e : xs.idxOf? x with
    | none => exact absurd h (List.idxOf?_eq_none_iff.mp e)
    | some i =>
      have g : xs[i]? = some x := by
        obtain ⟨hi, hx, _⟩ := List.idxOf?_eq_some_iff.mp e
        rw [List.getElem?_eq_getElem hi]; simpa using hx
      simp [shut, e, open_, ren, g]
  | num i => exact h.elim
  | con c => rfl
  | app f a hf ha => simp [shut, open_, ren, hf h.1, ha h.2]
theorem ren_id (t : Tm) : ren id t = t := by induction t <;> simp_all [ren]
theorem open_shut_same (xs : List Nat) (t : Tm) (h : In xs t) : open_ xs (shut xs t) = t := by
  have := open_shut id xs t h; rwa [List.map_id, ren_id] at this
end Tm
open Tm

/-- **The stored forms are the wrong thing to compare.** Opened again, an answer is the same whichever locals were counted (`xs` with `_every` in the notes, `ys` without) ... -/
theorem opened_same (xs ys : List Nat) (a : Tm) (hx : In xs a) (hy : In ys a) : open_ xs (shut xs a) = open_ ys (shut ys a) := by rw [open_shut_same xs a hx, open_shut_same ys a hy]
/-- ... while the stored forms of one answer can differ (the 15 cases) ... -/
theorem stored_differ : ∃ (xs ys : List Nat) (a : Tm), In xs a ∧ In ys a ∧ shut xs a ≠ shut ys a := ⟨[8, 9, 5], [5], .loc 5, by simp [In], by simp [In], by decide⟩
/-- ... and those of two answers can be the same (a wrong answer the old comparison would have passed) -/
theorem stored_hide : ∃ (xs ys : List Nat) (a b : Tm), In xs a ∧ In ys b ∧ shut xs a = shut ys b ∧ a ≠ b := ⟨[5], [6], .loc 5, .loc 6, by simp [In], by simp [In], by decide, by decide⟩
/-- **the new comparison (`agree`) says "same" exactly if the one who asks gets the same term** -/
theorem agree_exact (xs : List Nat) (a b : Tm) (h : In xs a) : open_ xs (shut xs a) = b ↔ a = b := by rw [open_shut_same xs a h]

/-- **A remembered answer is the fresh one.** `p q`: the search for the question `q`. Then: world `w`, room `l`, locals `xs`, answer `a`, notes `ts`. Now: world `w'`, room `n`, question `q'`, locals `xs.map r`. If
`key`: both questions have one stored form, `inq`, `inq'`, `ina`: which leaves out no local,
`cells`: what the search asked says today the same, about the locals of today,
`room`: there is at least as much room,
`blind`: the search does not look at the names of locals,
then the search made now gives the opened answer, letter by letter, and the same notes. (That it hangs on nothing else, as the counter of names or caches, is in the type of `p`.) -/
theorem remembered_is_fresh {T : Type} (p : Tm → Prog T (List Tm) Tm) (r : Nat → Nat) (xs : List Nat) (q q' a : Tm) (w w' : T → List Tm) (l n : Nat) (ts : List T)
    (found : run w l (p q) = some (a, ts))
    (key : shut (xs.map r) q' = shut xs q) (inq : In xs q) (inq' : In (xs.map r) q') (ina : In xs a)
    (cells : ∀ t ∈ ts, (w t).map (ren r) = w' t) (room : l ≤ n)
    (blind : ∀ (q : Tm) (w : T → List Tm) (l : Nat), run (fun t => (w t).map (ren r)) l (p (ren r q)) = (run w l (p q)).map fun x => (ren r x.1, x.2)) :
    run w' n (p q') = some (open_ (xs.map r) (shut xs a), ts) := by
  have e : q' = ren r q := by rw [← open_shut_same _ q' inq', key, open_shut r xs q inq]
  rw [e, open_shut r xs a ina]
  exact keep _ w' l n room _ (ren r a, ts) (by rw [blind, found]; rfl) cells

/-! None of the conditions can go: each time a search, and all the others hold. `r` is `id` where names play no part. -/
/-- `cells`: an instance it asked for is another today -/
theorem needs_cells : ∃ (p : Prog Nat (List Tm) Tm) (w w' : Nat → List Tm) (a : Tm) (ts : List Nat), run w 0 p = some (a, ts) ∧ run w' 0 p ≠ some (a, ts) :=
  ⟨.ask 7 fun v => .done (v.headD (.con 0)), fun _ => [.con 1], fun _ => [.con 2], .con 1, [7], by decide, by decide⟩
/-- `room`: less room, and the search is stopped -/
theorem needs_room : ∃ (p : Prog Nat (List Tm) Tm) (w : Nat → List Tm) (a : Tm) (ts : List Nat), run w 5 p = some (a, ts) ∧ run w 0 p ≠ some (a, ts) :=
  ⟨.room 5 (.done (.con 1)), fun _ => [], .con 1, [], by decide, by decide⟩
/-- `key`: another question -/
theorem needs_key : ∃ (p : Tm → Prog Nat (List Tm) Tm) (w : Nat → List Tm) (q q' a : Tm), run w 0 (p q) = some (a, []) ∧ run w 0 (p q') ≠ some (a, []) :=
  ⟨.done, fun _ => [], .con 1, .con 2, .con 1, by decide, by decide⟩
/-- `ina`: the answer has a local that is not counted; used later it still names the old one -/
theorem needs_ina : ∃ (r : Nat → Nat) (xs : List Nat) (a : Tm), ¬ In xs a ∧ open_ (xs.map r) (shut xs a) ≠ ren r a := ⟨(· + 1), [], .loc 5, by simp [In], by decide⟩
/-- `blind`: a search that looks at the name -/
theorem needs_blind : ∃ (p : Tm → Prog Nat (List Tm) Tm) (r : Nat → Nat) (xs : List Nat) (q a : Tm), In xs q ∧ In xs a ∧ shut (xs.map r) (ren r q) = shut xs q ∧ run (fun _ => []) 0 (p q) = some (a, []) ∧
    run (fun _ => []) 0 (p (ren r q)) ≠ some (open_ (xs.map r) (shut xs a), []) :=
  ⟨fun q => .done (if q = .loc 5 then .con 1 else .con 2), (· + 1), [5], .loc 5, .con 1, by simp [In], by simp [In], by decide, by decide, by decide⟩
/-- nothing else read: a search that reads the counter of names (or a cache) gives another answer at another moment -/
theorem needs_nothing_else : ∃ (search : Nat → Prog Nat (List Tm) Tm) (c c' : Nat), run (fun _ => []) 0 (search c) ≠ run (fun _ => []) 0 (search c') := ⟨fun c => .done (.con c), 0, 1, by decide⟩

/-! ## Names of binders (memo9)
Lean's own cache takes two questions for one if they are `==`, and `==` does not see names of binders. So what it says hangs on who asked first, and `cells` holds only up to names.
Then the remembered answer is the fresh one up to names, which is what `agree` compares. -/
inductive Nt where
  | con (c : Nat) | app (f a : Nt) | lam (name : Nat) (inst : Bool) (b : Nt)
  deriving DecidableEq
/-- without the names of binders; their kinds stay -/
def Nt.er : Nt → Nt
  | .con c => .con c
  | .app f a => .app f.er a.er
  | .lam _ i b => .lam 0 i b.er
/-- **A remembered answer is the fresh one but for names.** As `remembered_is_fresh` (locals left out: they are opened there), with a weaker `cells`: what the search asked, Lean's cache included, says the same today up to names.
`calm`: the search does not decide by names: from a world without names it comes to the same answer up to names, and asks the same. -/
theorem remembered_but_names {T V A : Type} (er : V → V) (era : A → A) (p : Prog T V A) (w w' : T → V) (l n : Nat) (a : A) (ts : List T)
    (found : run w l p = some (a, ts)) (cells : ∀ t ∈ ts, er (w t) = er (w' t)) (room : l ≤ n)
    (calm : ∀ (w : T → V) (l : Nat), (run w l p).map (fun x => (era x.1, x.2)) = (run (fun t => er (w t)) l p).map fun x => (era x.1, x.2)) :
    ∃ b, run w' n p = some (b, ts) ∧ era b = era a := by
  have h := calm w l
  rw [found] at h
  cases e : run (fun t => er (w t)) l p with
  | none => rw [e] at h; cases h
  | some x =>
    obtain ⟨a0, ts0⟩ := x
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have g := calm w' n
    rw [keep _ (fun t => er (w' t)) l n room p (a0, ts) e cells] at g
    cases e' : run w' n p with
    | none => rw [e'] at g; cases g
    | some y =>
      rw [e'] at g
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at g
      exact ⟨y.1, by rw [← g.2], g.1.trans h1.symm⟩
/-- a cache as Lean's: a question is found if it is the same up to names; else it is answered and kept -/
def cached (ans : Nt → Nt) (kept : List (Nt × Nt)) (q : Nt) : Nt := match kept.find? fun x => x.1.er == q.er with
  | some x => x.2
  | none => ans q
/-- whatever was asked before: the answers of such a cache are right up to names, if `ans` does not decide by them -/
theorem cached_right (ans : Nt → Nt) (calm : ∀ q q' : Nt, q.er = q'.er → (ans q).er = (ans q').er) (kept : List (Nt × Nt)) (ok : ∀ x ∈ kept, x.2 = ans x.1) (q : Nt) : (cached ans kept q).er = (ans q).er := by
  unfold cached
  split
  · next x h => rw [ok x (List.mem_of_find?_eq_some h)]; exact calm _ _ (by simpa using List.find?_some h)
  · rfl
/-- **and only up to names, also without any memory of ours** (the case of 1 Jan 2027, `fun j => Complex` against `fun a => Complex`): one question, asked with an empty cache and after another one -/
theorem names_hang_on_the_cache : ∃ (ans : Nt → Nt) (kept : List (Nt × Nt)) (q : Nt), (∀ q q' : Nt, q.er = q'.er → (ans q).er = (ans q').er) ∧ (∀ x ∈ kept, x.2 = ans x.1) ∧ cached ans kept q ≠ cached ans [] q :=
  ⟨id, [(.lam 1 false (.con 0), .lam 1 false (.con 0))], .lam 2 false (.con 0), fun _ _ h => h, by simp, by decide⟩
/-- the comparison without names is blind to nothing else: same constant, same shape, same kinds of binders -/
theorem er_sees : (∀ c d, (Nt.con c).er = (Nt.con d).er ↔ c = d) ∧ (∀ f a g b, (Nt.app f a).er = (Nt.app g b).er ↔ f.er = g.er ∧ a.er = b.er) ∧
    (∀ n m i j b c, (Nt.lam n i b).er = (Nt.lam m j c).er ↔ i = j ∧ b.er = c.er) := by simp [Nt.er]
end Memo3
#print axioms Memo3.charged_keeps_notes
#print axioms Memo3.uncharged_loses
#print axioms Memo3.reuse_right
#print axioms Memo3.keep
#print axioms Memo3.shallow_same
#print axioms Memo3.hint_which
#print axioms Memo3.file_time_part
#print axioms Memo3.company
#print axioms Memo3.watch_free
#print axioms Memo3.shared_count_fails
#print axioms Memo3.remembered_is_fresh
#print axioms Memo3.opened_same
#print axioms Memo3.stored_differ
#print axioms Memo3.stored_hide
#print axioms Memo3.agree_exact
#print axioms Memo3.needs_cells
#print axioms Memo3.needs_room
#print axioms Memo3.needs_key
#print axioms Memo3.needs_ina
#print axioms Memo3.needs_blind
#print axioms Memo3.needs_nothing_else
#print axioms Memo3.remembered_but_names
#print axioms Memo3.cached_right
#print axioms Memo3.names_hang_on_the_cache
#print axioms Memo3.er_sees
