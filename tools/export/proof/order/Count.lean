/- Several places go at once, by counting users (`Order::out`), and undo by the log (`Order::undo`). -/
import Order
namespace Struct

inductive Entry
  | dec (y : Nat)               -- the count of `y` went down by one
  | go (y : Nat) (c : Nat)      -- `y` went; its count was `c`
structure State where
  count : Nat → Nat
  gone : Nat → Bool
  stack : List Nat
  opened : List Nat             -- places whose needs were read, newest first
  log : List Entry
def set {α} (f : Nat → α) (y : Nat) (v : α) : Nat → α := fun z => if z = y then v else f z
namespace State
/-- One need `y` of a place that went. -/
def visit (s : State) (y : Nat) : State :=
  if s.gone y then s
  else if s.count y - 1 = 0 then
    { s with count := set s.count y 0, gone := set s.gone y true, stack := y :: s.stack, log := .go y 0 :: .dec y :: s.log }
  else { s with count := set s.count y (s.count y - 1), log := .dec y :: s.log }
/-- One place asked for. -/
def ask (s : State) (x : Nat) : State :=
  if s.gone x then s else { s with gone := set s.gone x true, stack := x :: s.stack, log := .go x (s.count x) :: s.log }
/-- `fuel` places at most are opened. -/
def run (needs : Nat → List Nat) : Nat → State → State
  | 0, s => s
  | k + 1, s => match s.stack with
    | [] => s
    | x :: r => run needs k ((needs x).foldl visit { s with stack := r, opened := x :: s.opened })
def back (c : (Nat → Nat) × (Nat → Bool)) : Entry → (Nat → Nat) × (Nat → Bool)
  | .dec y => (set c.1 y (c.1 y + 1), c.2)
  | .go y k => (set c.1 y k, set c.2 y false)
/-- Undo: the log from its newest entry. -/
def undo (s : State) : (Nat → Nat) × (Nat → Bool) := s.log.foldl back (s.count, s.gone)
end State
open State

/-! ## Undo -/
theorem set_same {α} (f : Nat → α) (y v) (h : f y = v) : set f y v = f := by funext z; unfold set; split <;> simp_all
theorem set_set {α} (f : Nat → α) (y v w) : set (set f y v) y w = set f y w := by funext z; unfold set; split <;> rfl
theorem undo_ask (s : State) (x) : (s.ask x).undo = s.undo := by
  unfold ask; split; · rfl
  rename_i h; simp only [undo, List.foldl, back, set_set]; rw [set_same _ _ _ rfl, set_same _ _ _ (by simpa using h)]
theorem undo_visit (s : State) (y) (h : s.gone y = false → 0 < s.count y) : (s.visit y).undo = s.undo := by
  unfold visit; split; · rfl
  rename_i hg; have hg : s.gone y = false := by simpa using hg
  have := h hg
  split
  · simp only [undo, List.foldl, back, set_set]; rw [set_same s.gone _ _ hg, set_same s.count _ _ (by simp [set]; omega)]
  · simp only [undo, List.foldl, back, set_set]; rw [set_same s.count _ _ (by simp [set]; omega)]

/-! ## Counting -/
/-- How often the places in `L` need `y`. -/
def occ (needs : Nat → List Nat) (L : List Nat) (y : Nat) : Nat := (L.map fun u => (needs u).count y).sum
/-- What holds while the needs `l` of the newest opened place are still to be read. `X`: what was asked for. -/
structure Inv (needs : Nat → List Nat) (n : Nat) (X : Nat → Prop) (l : List Nat) (s : State) : Prop where
  gone_iff : ∀ y, s.gone y = true ↔ y ∈ s.opened ∨ y ∈ s.stack
  nodup : (s.opened ++ s.stack).Nodup
  small : ∀ y, s.gone y = true → y < n
  count : ∀ y, s.gone y = false → s.count y + occ needs s.opened y = occ needs (List.range n) y + l.count y
  pos : ∀ y, s.gone y = false → 0 < y → y < n → 0 < s.count y
  zero : ∀ y ∈ l, 0 < y ∧ y < n
  why : ∀ y, s.gone y = true → X y ∨ 0 < y ∧ occ needs s.opened y = occ needs (List.range n) y + l.count y
  asked : ∀ y, X y → s.gone y = true

theorem split_perm {n} {L : List Nat} (h : L.Nodup) (hn : ∀ u ∈ L, u < n) : (L ++ (List.range n).filter (· ∉ L)).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).2
  · intro u; simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
    by_cases hu : u ∈ L <;> simp [hu]; exact hn u hu
  · refine List.nodup_append.2 ⟨h, List.nodup_range.filter _, ?_⟩
    intro a ha b hb e; simp only [List.mem_filter, decide_eq_true_eq] at hb; exact hb.2 (e ▸ ha)
theorem occ_split {needs : Nat → List Nat} {n L y} (h : L.Nodup) (hn : ∀ u ∈ L, u < n) :
    occ needs L y + occ needs ((List.range n).filter (· ∉ L)) y = occ needs (List.range n) y := by
  have p := split_perm h hn
  have := (p.map fun u => (needs u).count y).sum_nat; simpa [occ, List.sum_append] using this
theorem occ_pos {needs : Nat → List Nat} {L y} : 0 < occ needs L y ↔ ∃ u ∈ L, y ∈ needs u := by
  induction L with
  | nil => simp [occ]
  | cons u L ih => simp only [occ, List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp] at *; rw [← ih, ← List.count_pos_iff]; omega

section
variable {needs : Nat → List Nat} {n : Nat} {X : Nat → Prop}
theorem occ_le {l s} (h : Inv needs n X l s) (y) : occ needs s.opened y ≤ occ needs (List.range n) y := by
  have := occ_split (needs := needs) (y := y) (List.nodup_append.1 h.nodup).1 (fun u hu => h.small u ((h.gone_iff u).2 (.inl hu))); omega
theorem inv_visit {y l s} (h : Inv needs n X (y :: l) s) : Inv needs n X l (s.visit y) := by
  have le := occ_le h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hy := h6 y (by simp)
  have h6' : ∀ z ∈ l, 0 < z ∧ z < n := fun z hz => h6 z (List.mem_cons_of_mem _ hz)
  have cs : (y :: l).count y = l.count y + 1 := List.count_cons_self
  have cn : ∀ z, z ≠ y → (y :: l).count z = l.count z := fun z hz => List.count_cons_of_ne (Ne.symm hz)
  unfold visit
  by_cases hg : s.gone y = true
  · rw [ite_eq_left hg]
    refine ⟨h1, h2, h3, ?_, h5, h6', ?_, h8⟩
    · intro z hz; have := h4 z hz; rwa [cn z (by intro e; subst e; simp_all)] at this
    · intro z hz; rcases h7 z hz with h | h; · exact .inl h
      by_cases e : z = y
      · subst e; have := le z; omega
      · right; rwa [cn z e] at h
  · have hg : s.gone y = false := by simpa using hg
    have hc := h4 y hg; have hp := h5 y hg hy.1 hy.2
    have hno : ¬ (y ∈ s.opened ∨ y ∈ s.stack) := fun h => by have := (h1 y).2 h; simp [hg] at this
    rw [ite_eq_right (by simp [hg])]
    split
    · rename_i h0
      refine ⟨?_, ?_, ?_, ?_, ?_, h6', ?_, ?_⟩
      · intro z; by_cases e : z = y
        · subst e; simp [set]
        · simp [set, e, h1 z]
      · exact (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨fun h => hno (List.mem_append.1 h), h2⟩)
      · intro z; by_cases e : z = y
        · subst e; intro _; exact hy.2
        · simp only [set, e, ite_false]; exact h3 z
      · intro z; by_cases e : z = y
        · subst e; simp [set]
        · simp only [set, e, ite_false]; intro hz; have := h4 z hz; rwa [cn z e] at this
      · intro z; by_cases e : z = y
        · subst e; simp [set]
        · simp only [set, e, ite_false]; exact h5 z
      · intro z; by_cases e : z = y
        · subst e; intro _; right; refine ⟨hy.1, ?_⟩; show occ needs s.opened z = _; omega
        · simp only [set, e, ite_false]; intro hz; rw [← cn z e]; exact h7 z hz
      · intro z hz; by_cases e : z = y
        · subst e; simp [set]
        · simp only [set, e, ite_false]; exact h8 z hz
    · rename_i h0
      refine ⟨h1, h2, h3, ?_, ?_, h6', ?_, h8⟩
      · intro z hz; by_cases e : z = y
        · subst e; simp only [set, ite_true]; omega
        · simp only [set, e, ite_false]; have := h4 z hz; rwa [cn z e] at this
      · intro z hz; by_cases e : z = y
        · subst e; simp only [set, ite_true]; omega
        · simp only [set, e, ite_false]; exact h5 z hz
      · intro z hz; rw [← cn z (by intro e; subst e; simp_all)]; exact h7 z hz
theorem inv_fold {l s} (h : Inv needs n X l s) : Inv needs n X [] (l.foldl visit s) ∧ (l.foldl visit s).undo = s.undo ∧ (l.foldl visit s).opened = s.opened := by
  induction l generalizing s with
  | nil => exact ⟨h, rfl, rfl⟩
  | cons y l ih =>
    have hy := h.zero y (by simp)
    have := ih (inv_visit h)
    refine ⟨this.1, this.2.1.trans (undo_visit s y fun hg => h.pos y hg hy.1 hy.2), this.2.2.trans ?_⟩
    unfold visit; split; · rfl
    split <;> rfl

/-- The graph: every need stands behind the place that needs it. `check` sees to that. -/
def Down (needs : Nat → List Nat) (n : Nat) : Prop := ∀ u < n, ∀ y ∈ needs u, u < y ∧ y < n
variable (f : Down needs n)
include f
theorem inv_run : ∀ k s, Inv needs n X [] s → n ≤ s.opened.length + k → Inv needs n X [] (run needs k s) ∧ (run needs k s).stack = [] ∧ (run needs k s).undo = s.undo := by
  intro k; induction k with
  | zero =>
    intro s h hk; refine ⟨h, ?_, rfl⟩
    have hs : ∀ u ∈ s.opened ++ s.stack, u ∈ List.range n := fun u hu => List.mem_range.2 (h.small u ((h.gone_iff u).2 (List.mem_append.1 hu)))
    have := (split_perm h.nodup fun u hu => List.mem_range.1 (hs u hu)).length_eq
    simp only [List.length_append, List.length_range] at this
    exact List.eq_nil_of_length_eq_zero (show s.stack.length = 0 by omega)
  | succ k ih =>
    intro s h hk
    unfold run; split
    · rename_i e; exact ⟨h, e, rfl⟩
    · rename_i x r e
      have hx : x < n := h.small x ((h.gone_iff x).2 (.inr (by simp [e])))
      have nd := h.nodup; rw [e] at nd
      have h' : Inv needs n X (needs x) { s with stack := r, opened := x :: s.opened } := by
        have oc : ∀ y, occ needs (x :: s.opened) y = (needs x).count y + occ needs s.opened y := fun y => by simp [occ]
        refine ⟨?_, List.perm_middle.nodup_iff.1 nd, h.small, ?_, h.pos, ?_, ?_, h.asked⟩
        · intro y; rw [h.gone_iff y, e]; simp only [List.mem_cons]; constructor
          · rintro (h | h | h) <;> simp [h]
          · rintro ((h | h) | h) <;> simp [h]
        · intro y hy; have := h.count y hy; simp only [List.count_nil] at this; show s.count y + occ needs (x :: s.opened) y = _; rw [oc]; omega
        · intro y hy; have := f x hx y hy; omega
        · intro y hy; rcases h.why y hy with h | h; · exact .inl h
          right; refine ⟨h.1, ?_⟩; show occ needs (x :: s.opened) y = _; rw [oc]; simp only [List.count_nil] at h; omega
      obtain ⟨i1, i2, i3⟩ := inv_fold h'
      have := ih _ i1 (by rw [i3]; simp only [List.length_cons]; omega)
      exact ⟨this.1, this.2.1, this.2.2.trans i2⟩

/-- What the finished state means. -/
theorem gone_of_done {s} (h : Inv needs n X [] s) (hs : s.stack = []) {y} (hy : y < n) :
    s.gone y = false ↔ Reach (fun u v => u < n ∧ v ∈ needs u) X y := by
  have op : ∀ u, s.gone u = true ↔ u ∈ s.opened := fun u => by rw [h.gone_iff, hs]; simp
  have nd := (List.nodup_append.1 h.nodup).1
  have sp := fun y => occ_split (needs := needs) (y := y) nd (fun u hu => h.small u ((op u).2 hu))
  constructor
  · induction y using Nat.strongRecOn with
    | ind y ih =>
      intro hg
      have hX : ¬ X y := fun hx => by have := h.asked y hx; simp [hg] at this
      by_cases h0 : y = 0; · subst h0; exact .top hX
      have c := h.count y hg; have p := h.pos y hg (by omega) hy; have s1 := sp y; simp only [List.count_nil] at c
      obtain ⟨u, hu, hy'⟩ := occ_pos.1 (by omega : 0 < occ needs ((List.range n).filter (· ∉ s.opened)) y)
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
      have := f u hu.1 y hy'
      exact .step (ih u this.1 hu.1 (by have := op u; cases hgu : s.gone u <;> simp_all)) ⟨hu.1, hy'⟩ hX
  · intro r; induction r with
    | top h0 =>
      cases hg : s.gone 0; · rfl
      exfalso; rcases h.why 0 hg with h1 | h1; · exact h0 h1
      omega
    | @step u y _ e hX ih =>
      have hu := ih e.1
      cases hg : s.gone y; · rfl
      rcases h.why y hg with h1 | h1; · exact absurd h1 hX
      have s1 := sp y; simp only [List.count_nil] at h1
      have : 0 < occ needs ((List.range n).filter (· ∉ s.opened)) y :=
        occ_pos.2 ⟨u, by simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨e.1, fun hm => by have := (op u).2 hm; simp [hu] at this⟩, e.2⟩
      omega
/-- The program: ask for all of `xs`, then open what went until nothing is left. -/
def out (needs : Nat → List Nat) (n : Nat) (count : Nat → Nat) (xs : List Nat) : State :=
  run needs n (xs.foldl ask ⟨count, fun _ => false, [], [], []⟩)
end

/-- Asking changes no count. -/
theorem asks (xs : List Nat) : ∀ s : State, s.stack.Nodup → (∀ y, s.gone y = true ↔ y ∈ s.stack) →
    let s' := xs.foldl ask s
    s'.stack.Nodup ∧ (∀ y, s'.gone y = true ↔ y ∈ s'.stack) ∧ (∀ y, y ∈ s'.stack ↔ y ∈ s.stack ∨ y ∈ xs) ∧ s'.count = s.count ∧ s'.opened = s.opened ∧ s'.undo = s.undo := by
  induction xs with
  | nil => intro s h g; exact ⟨h, g, by simp, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro s h g
    have one : (s.ask x).stack.Nodup ∧ (∀ y, (s.ask x).gone y = true ↔ y ∈ (s.ask x).stack) ∧ (∀ y, y ∈ (s.ask x).stack ↔ y ∈ s.stack ∨ y = x) ∧ (s.ask x).count = s.count ∧ (s.ask x).opened = s.opened := by
      unfold ask; split
      · rename_i hg; refine ⟨h, g, fun y => ⟨.inl, ?_⟩, rfl, rfl⟩
        rintro (h | rfl)
        · exact h
        · exact (g _).1 hg
      · rename_i hg
        refine ⟨List.nodup_cons.2 ⟨fun m => hg ((g x).2 m), h⟩, fun y => ?_, fun y => by simp [or_comm], rfl, rfl⟩
        by_cases e : y = x
        · subst e; simp [set]
        · simp [set, e, g y]
    obtain ⟨a, b, c, d, e⟩ := one
    obtain ⟨a', b', c', d', e', f'⟩ := ih (s.ask x) a b
    refine ⟨a', b', fun y => ?_, d'.trans d, e'.trans e, f'.trans (undo_ask s x)⟩
    rw [List.foldl_cons, c' y, c y, List.mem_cons, or_assoc]

/-! ## What the program answers -/
/-- The count is right wherever it matters: at every place that is not asked for, and there somebody needs the place. -/
def Right (needs : Nat → List Nat) (n : Nat) (count : Nat → Nat) (xs : List Nat) : Prop :=
  ∀ y, y ∉ xs → count y = occ needs (List.range n) y ∧ (0 < y → y < n → 0 < count y)
section
variable {needs : Nat → List Nat} {n : Nat} {count : Nat → Nat} {xs : List Nat}
theorem out_inv (f : Down needs n) (hx : ∀ x ∈ xs, x < n) (r : Right needs n count xs) :
    Inv needs n (· ∈ xs) [] (out needs n count xs) ∧ (out needs n count xs).stack = [] ∧ (out needs n count xs).undo = (count, fun _ => false) := by
  obtain ⟨a, b, c, d, e, u⟩ := asks xs ⟨count, fun _ => false, [], [], []⟩ .nil (by simp)
  simp only [List.not_mem_nil, false_or] at c
  have no : ∀ y, (xs.foldl ask ⟨count, fun _ => false, [], [], []⟩).gone y = false → y ∉ xs := fun y hy m => by have := (b y).2 ((c y).2 m); simp [hy] at this
  have h : Inv needs n (· ∈ xs) [] (xs.foldl ask ⟨count, fun _ => false, [], [], []⟩) := by
    refine ⟨fun y => by rw [b, e]; simp, by rw [e]; exact a, fun y hy => hx y ((c y).1 ((b y).1 hy)), fun y hy => ?_, fun y hy => ?_, by simp, fun y hy => .inl ((c y).1 ((b y).1 hy)), fun y hy => (b y).2 ((c y).2 hy)⟩
    · rw [d, e]; simpa [occ] using (r y (no y hy)).1
    · rw [d]; exact (r y (no y hy)).2
  have := inv_run f n _ h (by omega)
  exact ⟨this.1, this.2.1, this.2.2.trans u⟩

/-- **(3a) What the counting takes out is exactly what is no longer reached.** -/
theorem out_ok (f : Down needs n) (hx : ∀ x ∈ xs, x < n) (r : Right needs n count xs) {y} (hy : y < n) :
    (out needs n count xs).gone y = true ↔ ¬ Reach (fun u v => u < n ∧ v ∈ needs u) (· ∈ xs) y := by
  obtain ⟨h, e, _⟩ := out_inv f hx r
  rw [← gone_of_done f h e hy]; simp
/-- **(3b) Undo gives back every count and every place.** -/
theorem undo_ok (f : Down needs n) (hx : ∀ x ∈ xs, x < n) (r : Right needs n count xs) : (out needs n count xs).undo = (count, fun _ => false) := (out_inv f hx r).2.2
/-- **(3c) No wasted step:** the needs of a place are read exactly once if it falls, and never if it stays. -/
theorem work_ok (f : Down needs n) (hx : ∀ x ∈ xs, x < n) (r : Right needs n count xs) :
    (out needs n count xs).opened.Nodup ∧ ∀ y < n, y ∈ (out needs n count xs).opened ↔ ¬ Reach (fun u v => u < n ∧ v ∈ needs u) (· ∈ xs) y := by
  obtain ⟨h, e, _⟩ := out_inv f hx r
  exact ⟨(List.nodup_append.1 h.nodup).1, fun y hy => by rw [← out_ok f hx r hy, h.gone_iff, e]; simp⟩
end
end Struct
