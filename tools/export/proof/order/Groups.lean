/- The real graph has circles; the program makes each circle one place. When does the answer for the places hold for the real graph? -/
import Merge
namespace Struct
section
variable (R : Nat → Nat → Prop) (root : Nat → Prop)
/-- Reached in the real graph. -/
inductive RawReach (gone : Nat → Prop) : Nat → Prop
  | root {v} : root v → ¬ gone v → RawReach gone v
  | step {u v} : RawReach gone u → R u v → ¬ gone v → RawReach gone v
/-- `at_ v`: the place of `v`, 0 if nobody needs it. The first two say no edge is lost, `back` none is invented, `one` that a place is a real circle. -/
structure Folded (E : Nat → Nat → Prop) (at_ : Nat → Nat) : Prop where
  top : ∀ v, root v → at_ v ≠ 0 ∧ E 0 (at_ v)
  edge : ∀ u v, R u v → at_ u ≠ 0 → at_ v ≠ 0 ∧ (at_ u = at_ v ∨ E (at_ u) (at_ v))
  back : ∀ p q, E p q → q ≠ 0 ∧ (p = 0 ∧ (∃ v, root v ∧ at_ v = q) ∨ p ≠ 0 ∧ ∃ u v, R u v ∧ at_ u = p ∧ at_ v = q)
  one : ∀ u v, at_ u ≠ 0 → at_ u = at_ v → Star (fun a b => R a b ∧ at_ b = at_ u) u v
end
/-- **What falls in the real graph with the whole circle `x` is what falls with the place `x`.** With `stretch_ok`: the stretch. -/
theorem folded_ok {R root E at_} (f : Folded R root E at_) {x : Nat} (h0 : x ≠ 0) (v : Nat) : RawReach R root (at_ · = x) v ↔ at_ v ≠ 0 ∧ Reach E (· = x) (at_ v) := by
  constructor
  · intro r; induction r with
    | root h g => have := f.top _ h; exact ⟨this.1, .step (.top (Ne.symm h0)) this.2 g⟩
    | step _ e g ih =>
      obtain ⟨a, b⟩ := f.edge _ _ e ih.1; refine ⟨a, ?_⟩
      rcases b with b | b
      · exact b ▸ ih.2
      · exact .step ih.2 b g
  · rintro ⟨hv, r⟩
    have key : ∀ p, Reach E (· = x) p → p = 0 ∨ ∀ v, at_ v = p → RawReach R root (at_ · = x) v := by
      intro p r; induction r with
      | top => exact .inl rfl
      | @step p q _ e g ih =>
        right; intro v hv
        obtain ⟨hq, h⟩ := f.back p q e
        have : ∃ w, at_ w = q ∧ RawReach R root (at_ · = x) w := by
          rcases h with ⟨_, w, a, b⟩ | ⟨hp, u, w, a, b, c⟩
          · exact ⟨w, b, .root a (by rw [b]; exact g)⟩
          · exact ⟨w, c, .step (ih.resolve_left hp u b) a (by rw [c]; exact g)⟩
        obtain ⟨w, a, b⟩ := this
        rcases f.one w v (by omega) (by omega) with rfl | s
        · exact b
        · clear hv; induction s with
          | one e => exact .step b e.1 (by rw [e.2, a]; exact g)
          | snoc _ e ih => exact .step ih e.1 (by rw [e.2, a]; exact g)
    exact (key _ r).resolve_left hv v rfl
end Struct
