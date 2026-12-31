/- Merges "`X` becomes `Y`": when is there a circle, and what do the counts become (`Order::rests`, `Order::point`)? -/
import Count
namespace Struct
/-- One proof for each open goal. -/
local macro "exacts" "[" ts:term,* "]" : tactic => do let ts := ts.getElems; `(tactic| ($[exact $ts];*))
/-- One edge or more. -/
inductive Plus (E : Nat → Nat → Prop) (a : Nat) : Nat → Prop
  | one {b} : E a b → Plus E a b
  | snoc {b c} : Plus E a b → E b c → Plus E a c
def Star (E : Nat → Nat → Prop) (a b : Nat) : Prop := a = b ∨ Plus E a b
/-- `X` is gone, and all who needed it need `Y`. -/
def Merged (E : Nat → Nat → Prop) (X Y u v : Nat) : Prop := u ≠ X ∧ (E u v ∧ v ≠ X ∨ E u X ∧ v = Y)
section
variable {E : Nat → Nat → Prop}
theorem Star.snoc {a b c} (h : Star E a b) (e : E b c) : Plus E a c := by rcases h with rfl | h; exacts [.one e, .snoc h e]
theorem Plus.append {a b c} (h : Star E a b) (h' : Plus E b c) : Plus E a c := by
  induction h' with | one e => exact h.snoc e | snoc _ e ih => exact .snoc ih e
/-- **(4a) A merge makes a circle exactly if `Y` rests on `X`.** -/
theorem merge_circle (free : ∀ a, ¬ Plus E a a) {X Y : Nat} (ne : Y ≠ X) : (∃ a, Plus (Merged E X Y) a a) ↔ Plus E Y X := by
  constructor
  · rintro ⟨a, h⟩
    have key : ∀ b, Plus (Merged E X Y) a b → Plus E a b ∨ Plus E a X ∧ Star E Y b := by
      intro b h; induction h with
      | one e => rcases e with ⟨_, ⟨e, _⟩ | ⟨e, rfl⟩⟩; exacts [.inl (.one e), .inr ⟨.one e, .inl rfl⟩]
      | snoc _ e ih =>
        rcases e with ⟨_, ⟨e, _⟩ | ⟨e, rfl⟩⟩ <;> rcases ih with i | ⟨i, j⟩
        exacts [.inl (.snoc i e), .inr ⟨i, .inr (j.snoc e)⟩, .inr ⟨.snoc i e, .inl rfl⟩, .inr ⟨i, .inl rfl⟩]
    rcases key a h with h | ⟨h, h'⟩
    · exact absurd h (free a)
    · exact h.append h'
  · intro h
    have key : ∀ b, Plus E Y b → (∃ u, Star (Merged E X Y) Y u ∧ E u X ∧ u ≠ X) ∨ Plus (Merged E X Y) Y b ∧ b ≠ X := by
      intro b h; induction h with
      | @one b e => by_cases c : b = X; exacts [.inl ⟨Y, .inl rfl, c ▸ e, ne⟩, .inr ⟨.one ⟨ne, .inl ⟨e, c⟩⟩, c⟩]
      | @snoc b c _ e ih =>
        rcases ih with ih | ⟨i, j⟩; · exact .inl ih
        by_cases k : c = X; exacts [.inl ⟨b, .inr i, k ▸ e, j⟩, .inr ⟨.snoc i ⟨j, .inl ⟨e, k⟩⟩, k⟩]
    rcases key X h with ⟨u, s, e, n⟩ | ⟨_, h⟩
    · exact ⟨Y, s.snoc ⟨n, .inr ⟨e, rfl⟩⟩⟩
    · exact absurd rfl h
theorem plus_lt (down : ∀ u v, E u v → u < v) {a b} (h : Plus E a b) : a < b := by
  induction h with | one e => exact down _ _ e | snoc _ e ih => have := down _ _ e; omega
/-- **(4b) If `Y` stands after `X`, there is none.** -/
theorem merge_later (down : ∀ u v, E u v → u < v) {X Y : Nat} (h : X < Y) : ¬ ∃ a, Plus (Merged E X Y) a a := by
  rw [merge_circle (fun a h => absurd (plus_lt down h) (Nat.lt_irrefl a)) (by omega)]; intro h; have := plus_lt down h; omega
/-- The first answer of `rests`: what holds `X` rests on it. -/
theorem holds_rests {X Y : Nat} (h : Dom E Y X) (ne : Y ≠ X) : Plus E Y X := by
  obtain ⟨l, w, _⟩ := reach_iff_way.1 h.1
  have key : ∀ y l, Way E 0 y l → Y ∈ l → Star E Y y := by
    intro y l w; induction w with
    | nil => intro m; exact .inl (by simpa using m)
    | snoc _ e ih => intro m; rcases List.mem_cons.1 m with rfl | m; exacts [.inl rfl, .inr ((ih m).snoc e)]
  exact (key _ l w (h.2 l w)).resolve_left ne
end
/-- **(4c) Any number of merges at once, each to a later place: the same numbering stays an order of need.** -/
theorem merges_down {needs : Nat → List Nat} {n : Nat} (f : Down needs n) (m : Nat → Nat) (h : ∀ y < n, y ≤ m y ∧ m y < n) : Down (fun u => (needs u).map m) n := by
  intro u hu y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; have := f u hu z hz; have := h z this.2; omega

/-- `Order::point`: one entry, however many users `X` has. -/
def into (X Y : Nat) (y : Nat) : Nat := if y = X then Y else y
def point (count : Nat → Nat) (X Y : Nat) : Nat → Nat := set count Y (count Y + count X)
theorem occ_into {needs : Nat → List Nat} {X Y : Nat} (ne : Y ≠ X) (L) (y) (h : y ≠ X) :
    occ (fun u => (needs u).map (into X Y)) L y = occ needs L y + if y = Y then occ needs L X else 0 := by
  have one : ∀ l : List Nat, (l.map (into X Y)).count y = l.count y + if y = Y then l.count X else 0 := by
    intro l; induction l with
    | nil => simp
    | cons z l ih => simp only [List.map_cons, List.count_cons, ih, into, beq_iff_eq]; by_cases a : z = X <;> by_cases b : z = y <;> by_cases c : y = Y <;> simp_all <;> omega
  induction L with
  | nil => simp [occ]
  | cons u L ih => simp only [occ, List.map_cons, List.sum_cons] at *; rw [one, ih]; split <;> omega
/-- **(4d) The counts are right after a merge,** so (3) says what falls with it, and undo is right too. `xs`: what earlier merges took away; so any number of merges. -/
theorem point_right {needs : Nat → List Nat} {n : Nat} {count : Nat → Nat} {X Y : Nat} {xs : List Nat} (ne : Y ≠ X) (hX : X ∉ xs)
    (r : Right needs n count xs) : Right (fun u => (needs u).map (into X Y)) n (point count X Y) (X :: xs) := by
  intro y hy; rw [List.mem_cons, not_or] at hy; obtain ⟨hy, hy'⟩ := hy
  have a := r y hy'; have b := r X hX
  unfold point set; rw [occ_into ne _ _ hy]; split
  · subst y; exact ⟨by omega, fun h h' => by have := a.2 h h'; omega⟩
  · exact ⟨by omega, a.2⟩
end Struct
