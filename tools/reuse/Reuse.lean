/- When may a result from an earlier text be used for this one? For ANY edit (deletion, merge, changed statement), after any number of edits. Core Lean only.
Goes on from `Work`, `same`, `cut_ok` in tool/builder/proof/Big.lean, which know deletions only. ASSUMED ABOUT LEAN, nowhere proved: its work on a declaration is such a
program, and every question it asks is in the notes, with the answer, ALSO "there is no such name". Our recorder writes no failed questions yet. -/
namespace Reuse

inductive Work (V : Type)
  | done (v : V)
  | ask (name : Nat) (next : Option V → Work V)
abbrev Env (V : Type) := Nat → Option V
def Work.run {V} (e : Env V) : Work V → V
  | .done v => v
  | .ask n k => (k (e n)).run e
/-- Questions with their answers, in the order they were asked. -/
abbrev Notes (V : Type) := List (Nat × Option V)
def Work.notes {V} (e : Env V) : Work V → Notes V
  | .done _ => []
  | .ask n k => (n, e n) :: (k (e n)).notes e
def fits {V} [DecidableEq V] (e : Env V) (q : Notes V) : Bool := q.all fun x => decide (e x.1 = x.2)

/-- If every noted question has the same answer now, the result is the same now, and so are the notes.
The notes are a certificate for the answer: S. Jukna, Boolean Function Complexity, 2012, section 14.3, as stated in CSLib (IsCertificate), https://github.com/leanprover/cslib. -/
theorem fits_same {V} [DecidableEq V] {e0 e : Env V} (p : Work V) (h : fits e (p.notes e0) = true) : p.run e = p.run e0 ∧ p.notes e = p.notes e0 := by
  induction p with
  | done v => exact ⟨rfl, rfl⟩
  | ask n k ih =>
    simp only [Work.notes, fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have i := ih (e0 n) h.2
    simp only [Work.run, Work.notes, h.1]; exact ⟨i.1, by rw [i.2]⟩

/-- **One changed answer, and no rule that reads only the notes may skip the file**: some program has these notes and this result, and another result now. -/
theorem must {V} [DecidableEq V] (e0 e : Env V) (v w : V) (q : Notes V) (was : fits e0 q = true) (now : fits e q = false) :
    ∃ p : Work V, p.notes e0 = q ∧ p.run e0 = v ∧ p.run e = w := by
  induction q with
  | nil => simp [fits] at now
  | cons x q ih =>
    obtain ⟨n, a⟩ := x
    simp only [fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at was
    by_cases c : e n = a
    · have now' : fits e q = false := by simpa [fits, c] using now
      obtain ⟨p, h, i, j⟩ := ih was.2 now'
      refine ⟨.ask n fun _ => p, ?_, i, j⟩; simp [Work.notes, was.1, h]
    · have all : ∀ q : Notes V, fits e0 q = true → ∃ p : Work V, p.notes e0 = q ∧ p.run e0 = v := by
        intro q; induction q with
        | nil => intro _; exact ⟨.done v, rfl, rfl⟩
        | cons y q ih =>
          intro h; simp only [fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨p, h', i⟩ := ih h.2; exact ⟨.ask y.1 fun _ => p, by simp [Work.notes, h.1, h'], i⟩
      obtain ⟨p, h, i⟩ := all q was.2
      refine ⟨.ask n fun b => if b = a then p else .done w, ?_, ?_, ?_⟩
      · simp [Work.notes, was.1, h]
      · simp [Work.run, was.1, i]
      · simp [Work.run, c]

/-! ## A whole text -/
def put {V} (e : Env V) (n : Nat) (v : Option V) : Env V := fun m => if m = n then v else e m
/-- Name and work, imports first. -/
abbrev Text (V : Type) := List (Nat × Work V)
/-- Everything compiled. -/
def make {V} : Env V → Text V → Env V
  | e, [] => e
  | e, (n, p) :: r => make (put e n (some (p.run e))) r

/-- Something kept from an earlier compile: the work it was made from, its notes, its result. -/
structure Kept (V : Type) where
  of : Work V
  notes : Notes V
  result : V
/-- It was really compiled so, in some earlier state, whichever. -/
def Kept.True {V} (k : Kept V) : Prop := ∃ e0, k.notes = k.of.notes e0 ∧ k.result = k.of.run e0

/-- The builder: `find` offers something kept for this text (by its own text, so `of` is right); it is taken if its notes fit what is there NOW, else the file is compiled.
The number counts the compiles. -/
def build {V} [DecidableEq V] (find : Nat → Work V → Option (Kept V)) : Env V → Text V → Env V × Nat
  | e, [] => (e, 0)
  | e, (n, p) :: r =>
    match (find n p).filter fun k => fits e k.notes with
    | some k => build find (put e n (some k.result)) r
    | none => let x := build find (put e n (some (p.run e))) r; (x.1, x.2 + 1)

/-- **Reuse gives exactly the full compile**, for every edit and after any number of them, from results of several earlier texts mixed.
A small case of consistency of change propagation: U. Acar, M. Blume, J. Donham, A Consistent Semantics of Self-Adjusting Computation, 2011, Theorems 1 and 2, https://arxiv.org/abs/1106.0478. -/
theorem build_right {V} [DecidableEq V] (find : Nat → Work V → Option (Kept V)) (h : ∀ n p k, find n p = some k → k.of = p ∧ k.True) (t : Text V) :
    ∀ e, (build find e t).1 = make e t := by
  induction t with
  | nil => intro e; rfl
  | cons x r ih =>
    intro e; obtain ⟨n, p⟩ := x
    simp only [build, make]; split
    · rename_i k c
      obtain ⟨c, f⟩ := Option.filter_eq_some_iff.mp c
      obtain ⟨rfl, e0, a, b⟩ := h n p k c
      rw [ih, b, ← (fits_same k.of (a ▸ f)).1]
    · exact ih _

/-- Without failed questions it is false: 1 asked for 0 and found nothing; now 0 is there. So a NEW name (merge, moved lemma) needs notes the recorder does not write. -/
theorem failed_needed : ∃ (p : Work Nat) (e0 e : Env Nat), fits e ((p.notes e0).filter fun x => x.2.isSome) = true ∧ p.run e ≠ p.run e0 :=
  ⟨.ask 0 fun a => .done (a.getD 7), fun _ => none, fun _ => some 1, by decide, by decide⟩
/-! ## What is believed about the real tools, each as a hypothesis with a name (31 Dec 2026)
`T`: texts with options, `S`: compiler, Mathlib, recorder, environment (`STATE` in build.py), `R`: results. The evidence and the tripwire of each stand in the report. -/
theorem notes_true {V} (p : Work V) (e : Env V) : ∀ x ∈ p.notes e, e x.1 = x.2 := by
  induction p with
  | done v => intro x h; cases h
  | ask n k ih => intro x h; rcases List.mem_cons.1 h with rfl | h
                  · rfl
                  · exact ih _ x h
/-- One real compile: what comes out, and the keys (64 bits) the recorder writes. -/
structure Real (T S V : Type) where
  out : T → S → Env V → V
  keys : T → S → Env V → List Nat
/-- What the checker reads: `key` of a name, `sum` of an answer, over the compiled files below. -/
structure Sums (V : Type) where
  key : Nat → Nat
  sum : Option V → Nat
  always : Nat → Prop   -- names that count as asked by every file (`_@`, whole tables)

/-- text, options, state and answers are all the input: some program of questions gives every result -/
def InputIsAll {T S V} (r : Real T S V) (prog : T → S → Work V) : Prop := ∀ t s e, r.out t s e = (prog t s).run e
/-- every question of that program is in the notes, or about a name that always counts -/
def EveryQuestionNoted {T S V} (r : Real T S V) (c : Sums V) (prog : T → S → Work V) : Prop := ∀ t s e, ∀ x ∈ (prog t s).notes e, c.key x.1 ∈ r.keys t s e ∨ c.always x.1
/-- `own`: questions to one of the three tables with keys of their own (`monoExt`, `baseExt`, `customEliminatorExt`). `seen`: those asked through the hooked functions.
**Lean reads what other files put into these tables only through `getDeclCore?` and `getCustomEliminator?`.** Read off the source and the machine code of Lean 4.34.1 (tables-readers.sh lists every reader); another Lean: list again. -/
def TablesReadHere {T S V} (prog : T → S → Work V) (own : Nat → Prop) (seen : T → S → Env V → List Nat) : Prop := ∀ t s e, ∀ x ∈ (prog t s).notes e, own x.1 → x.1 ∈ seen t s e
/-- each hook writes the key the checker computes; planted edits with a hook cut out are judged wrong, with it right -/
def HooksWrite {T S V} (r : Real T S V) (c : Sums V) (seen : T → S → Env V → List Nat) : Prop := ∀ t s e, ∀ n ∈ seen t s e, c.key n ∈ r.keys t s e
/-- all other questions, as before -/
def OthersNoted {T S V} (r : Real T S V) (c : Sums V) (prog : T → S → Work V) (own : Nat → Prop) : Prop := ∀ t s e, ∀ x ∈ (prog t s).notes e, ¬ own x.1 → c.key x.1 ∈ r.keys t s e ∨ c.always x.1
/-- The exact keys of the tables keep every question noted, if the three hold. -/
theorem noted_with_tables {T S V} (r : Real T S V) (c : Sums V) (prog : T → S → Work V) (own : Nat → Prop) (seen : T → S → Env V → List Nat)
    (here : TablesReadHere prog own seen) (hooks : HooksWrite r c seen) (others : OthersNoted r c prog own) : EveryQuestionNoted r c prog := by
  intro t s e x h; by_cases o : own x.1
  · exact .inl (hooks t s e _ (here t s e x h o))
  · exact others t s e x h o
/-- equal sums are equal answers -/
def SumsTellApart {V} (c : Sums V) : Prop := ∀ a b, c.sum a = c.sum b → a = b
/-- the old folder holds what the old text gave, and its notes are of that compile -/
def OldIsOfItsText {T S V} (r : Real T S V) (t : T) (s : S) (e0 : Env V) (old : V) (ks : List Nat) : Prop := old = r.out t s e0 ∧ ks = r.keys t s e0
/-- what `reuse` has checked when it says `same`: for every key in the notes, all names with that key have the same sum now -/
def SaidSame {V} (c : Sums V) (ks : List Nat) (e0 e : Env V) : Prop := ∀ n, c.key n ∈ ks ∨ c.always n → c.sum (e0 n) = c.sum (e n)

/-- **`same` is right**, if the four hypotheses hold. Text, options and state are one `t` and one `s`: build.py and `reuse` compare them, they are no belief. -/
theorem same_is_right {T S V} [DecidableEq V] (r : Real T S V) (c : Sums V) (prog : T → S → Work V)
    (input : InputIsAll r prog) (noted : EveryQuestionNoted r c prog) (apart : SumsTellApart c)
    (t : T) (s : S) (e0 e : Env V) (old : V) (ks : List Nat) (of : OldIsOfItsText r t s e0 old ks) (said : SaidSame c ks e0 e) :
    old = r.out t s e := by
  have h : fits e ((prog t s).notes e0) = true := by
    refine List.all_eq_true.2 fun x hx => decide_eq_true ?_
    have h1 := apart _ _ (said x.1 (of.2 ▸ noted t s e0 x hx))
    exact h1.symm.trans (notes_true _ e0 x hx)
  rw [of.1, input, input, (fits_same _ h).1]

end Reuse
#print axioms Reuse.build_right
#print axioms Reuse.must
#print axioms Reuse.same_is_right
