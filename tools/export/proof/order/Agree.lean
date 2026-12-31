/- Graph answer = answer of the rules. 31 Dec 2026 (Claude Opus 5.6). The rules: a declaration stays by itself, or because one that stays needs it by its term, or
because of a holder (a word in what stays, or itself at work unseen) that is not gone, whose conditions stay too (`x.foo`: its type; an instance: its heading).
The graph: holders and shared gates are places; a place passes on only while all in its `also` stays (`Walk` in `words.rs`). -/
import Groups
namespace Struct
variable {V : Type}
/-- What a walk reaches that does not enter `gone` and passes on from `u` only while all of `also u` is reached. -/
inductive Walk (E : V → V → Prop) (root : V → Prop) (also : V → V → Prop) (gone : V → Prop) : V → Prop
  | root {v} : root v → ¬ gone v → Walk E root also gone v
  | step {u v} : Walk E root also gone u → (∀ c, also u c → Walk E root also gone c) → E u v → ¬ gone v → Walk E root also gone v

/-! ## 1. The rules and the graph -/
/-- `D`: declarations, lines, files. `H`: holders. `K`: kinds of condition. -/
structure Rules (D H K : Type) where
  base : D → Prop            -- stays by itself
  term : D → D → Prop        -- needs by its term, or as its file or line
  owner : H → Option D       -- where the word stands; none: at work unseen
  hits : H → D → K → Prop    -- can mean it, under condition `K`
  cond : K → D → D → Prop    -- under `K`, target `q` is held only while this stays
variable {D H K : Type}
/-- The rules' own answer (`exact`). -/
inductive Stays (r : Rules D H K) (gone : H → Prop) : D → Prop
  | base {q} : r.base q → Stays r gone q
  | term {p q} : Stays r gone p → r.term p q → Stays r gone q
  | word {h p q k} : r.owner h = some p → Stays r gone p → ¬ gone h → r.hits h q k → (∀ c, r.cond k q c → Stays r gone c) → Stays r gone q
  | unseen {h q k} : r.owner h = none → ¬ gone h → r.hits h q k → (∀ c, r.cond k q c → Stays r gone c) → Stays r gone q
inductive Node (D H K : Type) | decl (d : D) | hold (h : H) | gate (q : D) (k : K)
namespace Rules
variable (r : Rules D H K)
inductive Edge : Node D H K → Node D H K → Prop
  | term {p q} : r.term p q → Edge (.decl p) (.decl q)
  | word {h p} : r.owner h = some p → Edge (.decl p) (.hold h)
  | hits {h q k} : r.hits h q k → Edge (.hold h) (.gate q k)
  | gate {q k} : Edge (.gate q k) (.decl q)
inductive Root : Node D H K → Prop
  | base {q} : r.base q → Root (.decl q)
  | unseen {h} : r.owner h = none → Root (.hold h)
inductive Also : Node D H K → Node D H K → Prop
  | gate {q k c} : r.cond k q c → Also (.gate q k) (.decl c)
/-- Only holders are taken out. -/
def Gone (gone : H → Prop) : Node D H K → Prop | .hold h => gone h | _ => False
/-- What a reached place means in the rules. -/
def Means (gone : H → Prop) : Node D H K → Prop
  | .decl d => Stays r gone d
  | .hold h => ¬ gone h ∧ ∀ p, r.owner h = some p → Stays r gone p
  | .gate q k => ∃ h, ¬ gone h ∧ r.hits h q k ∧ ∀ p, r.owner h = some p → Stays r gone p
/-- **Graph answer = answer of the rules, for every set of holders taken out.** -/
theorem agree (gone : H → Prop) (q : D) : Walk r.Edge r.Root r.Also (Gone gone) (.decl q) ↔ Stays r gone q := by
  constructor
  · suffices ∀ v, Walk r.Edge r.Root r.Also (Gone gone) v → r.Means gone v from this _
    intro v w; induction w with
    | root h g => cases h with
      | base h => exact .base h
      | unseen h => exact ⟨g, fun p e => by simp [h] at e⟩
    | step _ _ e g ih ic => cases e with
      | term e => exact .term ih e
      | word e => exact ⟨g, fun p e' => by rw [e] at e'; cases e'; exact ih⟩
      | hits e => exact ⟨_, ih.1, e, ih.2⟩
      | @gate q k =>
        obtain ⟨h, a, b, c⟩ := ih
        have cs : ∀ c, r.cond k q c → Stays r gone c := fun c hc => ic _ (.gate hc)
        cases o : r.owner h with
        | none => exact .unseen o a b cs
        | some p => exact .word o (c p o) a b cs
  · intro s; induction s with
    | base h => exact .root (.base h) id
    | term _ e ih => exact .step ih (fun _ h => nomatch h) (.term e) id
    | word o _ g b _ ih ic =>
      have a := Walk.step (gone := Gone gone) ih (fun _ h => nomatch h) (Edge.word o) g
      exact .step (.step a (fun _ h => nomatch h) (.hits b) id) (fun _ h => by cases h with | gate h => exact ic _ h) .gate id
    | unseen o g b _ ic =>
      have a := Walk.root (E := r.Edge) (also := r.Also) (gone := Gone gone) (Root.unseen o) g
      exact .step (.step a (fun _ h => nomatch h) (.hits b) id) (fun _ h => by cases h with | gate h => exact ic _ h) .gate id
end Rules

/-! ## 2. What the order may leave out -/
/-- **Without `also` more stays, so what is said to fall falls: never too many lines.** -/
theorem never_too_many {E : V → V → Prop} {root also gone v} (w : Walk E root also gone v) : Walk E root (fun _ _ => False) gone v := by
  induction w with
  | root h g => exact .root h g
  | step _ _ e g ih _ => exact .step ih (fun _ h => h.elim) e g
/-- **Edges from elsewhere into what is there anyway may go.** `A`: reached by the edges that stay, with nothing of `gone` on the way. -/
theorem drop_ok {E : V → V → Prop} {root also gone} {A : V → Prop} (hA : ∀ a, A a → Walk (fun u v => E u v ∧ (A v → A u)) root also gone a) (v : V) :
    Walk (fun u v => E u v ∧ (A v → A u)) root also gone v ↔ Walk E root also gone v := by
  constructor
  · intro w; induction w with
    | root h g => exact .root h g
    | step _ _ e g ih ic => exact .step ih ic e.1 g
  · intro w; induction w with
    | root h g => exact .root h g
    | @step u v _ _ e g ih ic => exact (Classical.em (A v)).elim (hA v) fun n => .step ih ic ⟨e, fun a => (n a).elim⟩ g

/-! ## 3. Where the gap was: a circle goes as a whole -/
/-- The order's answer for a set of places is the real one if the set is made of whole circles (`at_`), **and that was the silent assumption**. -/
theorem folded_set {R root E at_} (f : Folded R root E at_) {X : Nat → Prop} (h0 : ¬ X 0) (v : Nat) :
    RawReach R root (fun v => X (at_ v)) v ↔ at_ v ≠ 0 ∧ Reach E X (at_ v) := by
  constructor
  · intro r; induction r with
    | root h g => have := f.top _ h; exact ⟨this.1, .step (.top h0) this.2 g⟩
    | step _ e g ih =>
      obtain ⟨a, b⟩ := f.edge _ _ e ih.1; refine ⟨a, ?_⟩
      rcases b with b | b
      · rw [← b]; exact ih.2
      · exact .step ih.2 b g
  · rintro ⟨hv, r⟩
    have key : ∀ p, Reach E X p → p = 0 ∨ ∀ v, at_ v = p → RawReach R root (fun v => X (at_ v)) v := by
      intro p r; induction r with
      | top => exact .inl rfl
      | @step p q _ e g ih =>
        right; intro v hv
        obtain ⟨hq, h⟩ := f.back p q e
        have : ∃ w, at_ w = q ∧ RawReach R root (fun v => X (at_ v)) w := by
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
/-- The gap in small: file 1 (needed from outside) has a word 2 for declaration 3, and 3 needs its file. All three are one circle. Without the word the file stays,
but the order, asked for the word's place, lets it fall. -/
theorem gap : let R := fun a b => (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
    RawReach R (· = 1) (· = 2) 1 ∧ ¬ RawReach R (· = 1) (fun v => (fun _ => 1) v = (fun _ => 1) 2) 1 := by
  refine ⟨.root rfl (by decide), fun r => ?_⟩
  cases r with
  | root _ g => exact g rfl
  | step _ _ g => exact g rfl
end Struct
