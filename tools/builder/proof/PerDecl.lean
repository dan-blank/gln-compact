/-! When is "only the changed declarations again" the same as a compile of everything? Core Lean only. `Reuse.lean` has the version for whole files.
A CELL is anything a later command can see and that has an answer: a constant's statement, its body (a cell of its own), the row of `simp` lemmas or instances under one head IN THEIR ORDER,
an attribute, a word of the grammar, a namespace, "there is no such name", and what is not a name at all: options, `open`, `variable`, counters for `_proof_N`, `inst..`, the store of
helper lemmas that later commands share. ASSUMED ABOUT LEAN, nowhere proved: a command is a program that only asks cells and then writes cells. -/
namespace PerDecl

inductive Prog (V R : Type)
  | done (r : R)
  | ask (cell : Nat) (next : Option V → Prog V R)
abbrev Env (V : Type) := Nat → Option V
abbrev Writes (V : Type) := List (Nat × Option V)   -- `none`: taken away (`attribute [-simp]`)
variable {V R : Type}
def Prog.run (e : Env V) : Prog V R → R
  | .done r => r
  | .ask c k => (k (e c)).run e
/-- the cells it asked, in this state -/
def Prog.asks (e : Env V) : Prog V R → List Nat
  | .done _ => []
  | .ask c k => c :: (k (e c)).asks e

/-- **The one fact all else rests on**: if every cell it asked in the state `a` has the same answer in `b`, it does the same in `b`, asks the same, and so gives the same. -/
theorem same_answers {a b : Env V} (p : Prog V R) (h : ∀ c ∈ p.asks a, a c = b c) : p.run a = p.run b ∧ p.asks a = p.asks b := by
  induction p with
  | done r => exact ⟨rfl, rfl⟩
  | ask c k ih =>
    have h0 : a c = b c := h c (by simp [Prog.asks])
    have i := ih (a c) fun x hx => h x (by simp [Prog.asks, hx])
    simp only [Prog.run, Prog.asks, ← h0]; exact ⟨i.1, by rw [i.2]⟩

def put (e : Env V) (c : Nat) (v : Option V) : Env V := fun x => if x = c then v else e x
def write (e : Env V) (ws : Writes V) : Env V := ws.foldl (fun e w => put e w.1 w.2) e
theorem write_other (ws : Writes V) : ∀ (e : Env V) (c : Nat), (∀ w ∈ ws, w.1 ≠ c) → write e ws c = e c := by
  induction ws with
  | nil => intro e c _; rfl
  | cons w r ih =>
    intro e c h; show write (put e w.1 w.2) r c = e c
    rw [ih _ c fun x hx => h x (by simp [hx])]; simp [put, Ne.symm (h w (by simp))]
/-- `a` and `b` give the same answer in every cell outside `D` -/
def Off (D : Nat → Prop) (a b : Env V) : Prop := ∀ c, ¬ D c → a c = b c
theorem write_off {D : Nat → Prop} (ws : Writes V) : ∀ {a b : Env V}, Off D a b → Off D (write a ws) (write b ws) := by
  induction ws with
  | nil => intro a b h; exact h
  | cons w r ih => intro a b h; exact ih fun c hc => by by_cases e : c = w.1 <;> simp [put, e]; exact h c hc

/-- A command: what it sees of the state (its file and the imports; the rest is `none`), and its work. All commands of all files stand in one list, imports first. -/
structure Cmd (V : Type) where
  sees : Nat → Bool
  work : Prog V (Writes V)
def Cmd.view (k : Cmd V) (e : Env V) : Env V := fun c => if k.sees c then e c else none
def Cmd.out (k : Cmd V) (e : Env V) : Writes V := k.work.run (k.view e)
def Cmd.asks (k : Cmd V) (e : Env V) : List Nat := k.work.asks (k.view e)
/-- everything compiled -/
def full : Env V → List (Cmd V) → Env V
  | e, [] => e
  | e, k :: r => full (write e (k.out e)) r
theorem out_same {a b : Env V} (k : Cmd V) (h : ∀ c ∈ k.asks a, a c = b c) : k.out a = k.out b ∧ k.asks a = k.asks b :=
  same_answers k.work fun c hc => by show (if _ then _ else _) = (if _ then _ else _); rw [h c hc]

/-! ## 1. What stays: commands after the change -/
/-- No command of the list asked a cell of `D` (looked at in the OLD compile, where the notes are from). -/
def Avoid (D : Nat → Prop) : Env V → List (Cmd V) → Prop
  | _, [] => True
  | e, k :: r => (∀ c ∈ k.asks e, ¬ D c) ∧ Avoid D (write e (k.out e)) r
/-- what each command wrote, one after the other -/
def outs : Env V → List (Cmd V) → List (Writes V)
  | _, [] => []
  | e, k :: r => k.out e :: outs (write e (k.out e)) r

/-- **What does not ask for it stays.** `old`, `new`: the states after the changed command; they differ in cells of `D` only. If the notes of all later commands (this file and all above) avoid `D`,
every one of them writes exactly what it wrote before. NOT said: what to do if a note hits `D` (see `replay_right`), and nothing about cells Lean asks without a note. -/
theorem rest_stays {D : Nat → Prop} (l : List (Cmd V)) : ∀ {old new : Env V}, Off D old new → Avoid D old l → outs new l = outs old l ∧ Off D (full old l) (full new l) := by
  induction l with
  | nil => intro old new h _; exact ⟨rfl, h⟩
  | cons k r ih =>
    intro old new h ⟨a, b⟩; have s := (out_same (b := new) k fun c hc => h c (a c hc)).1
    have i := ih (write_off (k.out old) h) b
    simp only [outs, full, ← s]; exact ⟨by rw [i.1], i.2⟩

/-- The most common case, **only a proof changed**: the new command writes in the cells outside `D` what the old one wrote (statement, attributes, scope, counters); `D` is its body and the helper lemmas of its proof.
Then all of `rest_stays` holds. The kernel CAN ask for the body of a theorem, so "nobody asks for bodies" is a condition on notes, not a fact about Lean. -/
theorem only_proof {D : Nat → Prop} (e : Env V) (old new : Cmd V) (l : List (Cmd V)) (shown : Off D (write e (old.out e)) (write e (new.out e)))
    (notes : Avoid D (write e (old.out e)) l) : outs (write e (new.out e)) l = outs (write e (old.out e)) l := (rest_stays l shown notes).1

/-! ## 2. The changed declaration itself, checked on top of the FINISHED old file -/
/-- **When the finished file is as good as the right place in it.** `here`: the state at its place; `top`: the state after the old file is finished, wrong in the cells `L`
(all that the old command and later ones wrote, all that ended with the file: `local`, `open`, options). If the check itself asked no cell of `L`, it came out as it does at its place.
So the check needs ITS OWN notes, made while it runs, and the list `L`; nothing of it is in the notes of the big run. -/
theorem on_top {L : Nat → Prop} {here top : Env V} (p : Prog V R) (wrong : Off L top here) (guard : ∀ c ∈ p.asks top, ¬ L c) : p.run top = p.run here :=
  (same_answers p fun c hc => wrong c (guard c hc)).1

/-- **The guard "the finished term does not name a later constant" is NOT enough**: whatever set of names we look for in the result, some program names none of them, and passes on top but fails at its place.
Lean does so: a `simp` lemma proved by `rfl`, `@[reducible]` set later, `attribute [-simp]` that ended with the file. (The kernel accepts the term at its place too: the statement IS proved, only the TEXT does not compile.) -/
theorem term_guard_fails (later : Nat) : ∃ (p : Prog Nat (Bool × List Nat)) (here top : Env Nat), Off (· = later) top here ∧ (p.run top).1 = true ∧ later ∉ (p.run top).2 ∧ (p.run here).1 = false :=
  ⟨.ask later fun a => .done (a.isSome, []), fun _ => none, fun c => if c = later then some 0 else none, fun c h => by simp [show c ≠ later from h], by simp [Prog.run], by simp [Prog.run], by simp [Prog.run]⟩

/-! ## 3. The exact place without the old file: from the top, statements only, stop after the change -/
/-- A command as statement and proof: `head` is what it shows, `body` what only its proof writes. -/
structure Two (V : Type) where
  head : Cmd V
  body : Cmd V
def whole (e : Env V) : List (Two V) → Env V
  | [] => e
  | k :: r => let e1 := write e (k.head.out e); whole (write e1 (k.body.out e1)) r
def heads (e : Env V) : List (Two V) → Env V
  | [] => e
  | k :: r => heads (write e (k.head.out e)) r
/-- proofs write in `D` only, and no head asked for a cell of `D` (looked at in the run with heads) -/
def Clean (D : Nat → Prop) : Env V → Env V → List (Two V) → Prop
  | _, _, [] => True
  | w, h, k :: r => (∀ c ∈ k.head.asks h, ¬ D c) ∧ (let w1 := write w (k.head.out w); (∀ x ∈ k.body.out w1, D x.1) ∧ Clean D (write w1 (k.body.out w1)) (write h (k.head.out h)) r)
/-- **The state in front of the changed declaration is right without any proof before it**, in every cell but `D`; so with `on_top` the declaration may be checked there. Needs no notes of the big run:
the run with heads makes its own. NOT said: that the skipped proofs are right (they are: same text, same questions, `rest_stays`). -/
theorem heads_place {D : Nat → Prop} (l : List (Two V)) : ∀ {w h : Env V}, Off D h w → Clean D w h l → Off D (heads h l) (whole w l) := by
  induction l with
  | nil => intro w h o _; exact o
  | cons k r ih =>
    intro w h o ⟨a, b, c⟩; have s := (out_same (b := w) k.head fun x hx => o x (a x hx)).1
    refine ih (fun x hx => ?_) c
    rw [write_other _ _ x fun y hy e => hx (e ▸ b y hy), s]; exact write_off _ o x hx

/-! ## 4. Any edit: every command either from its notes or again -/
/-- what is kept of a command: the cells it asked with the answers, and its writes -/
structure Kept (V : Type) where
  asked : List (Nat × Option V)
  out : Writes V
def fits [DecidableEq V] (e : Env V) (q : List (Nat × Option V)) : Bool := q.all fun x => decide (e x.1 = x.2)
/-- It is from a compile of the same text of this command in some state, whichever, and its notes hold EVERY question; more is allowed (coarse notes, equal hashes, the questions of the next command). -/
def Honest (k : Cmd V) (o : Kept V) : Prop := ∃ e0, o.out = k.out e0 ∧ (∀ x ∈ o.asked, e0 x.1 = x.2) ∧ ∀ c ∈ k.asks e0, ∃ v, (c, v) ∈ o.asked
theorem kept_right [DecidableEq V] {k : Cmd V} {o : Kept V} (h : Honest k o) {e : Env V} (f : fits e o.asked = true) : o.out = k.out e := by
  obtain ⟨e0, a, b, c⟩ := h; rw [a]
  refine (out_same k fun x hx => ?_).1; obtain ⟨v, hv⟩ := c x hx
  have := List.all_eq_true.1 f _ hv; simp only [decide_eq_true_eq] at this; rw [this]; exact b _ hv
/-- the new text, each command with what is kept for it, if anything -/
def replay [DecidableEq V] : Env V → List (Cmd V × Option (Kept V)) → Env V
  | e, [] => e
  | e, (k, o) :: r => replay (write e (match o.filter fun o => fits e o.asked with | some o => o.out | none => k.out e)) r
/-- **Notes per command give exactly the full compile, for every edit**, all cells equal. Price: the answers must be known for EVERY cell, also counters and stores inside the file. -/
theorem replay_right [DecidableEq V] (l : List (Cmd V × Option (Kept V))) : ∀ e, (∀ x ∈ l, ∀ o, x.2 = some o → Honest x.1 o) → replay e l = full e (l.map (·.1)) := by
  induction l with
  | nil => intro e _; rfl
  | cons x r ih =>
    intro e h; obtain ⟨k, o⟩ := x; simp only [replay, List.map, full]
    have : (match o.filter fun o => fits e o.asked with | some o => o.out | none => k.out e) = k.out e := by
      split
      · rename_i o' c; obtain ⟨c, f⟩ := Option.filter_eq_some_iff.mp c; exact kept_right (h (k, o) (by simp) o' c) f
      · rfl
    rw [this]; exact ih _ fun y hy => h y (by simp [hy])

/-- **Each condition is needed.** One question without a note (a counter, the store of helper lemmas, an answer taken from the memory for searches), and the result kept is a wrong one though all notes fit. -/
theorem lost_note_breaks : ∃ (k : Cmd Nat) (o : Kept Nat) (e0 e : Env Nat), o.out = k.out e0 ∧ (∀ x ∈ o.asked, e0 x.1 = x.2) ∧ fits e o.asked = true ∧ o.out ≠ k.out e :=
  ⟨⟨fun _ => true, .ask 0 fun a => .done [(1, a)]⟩, ⟨[], [(1, none)]⟩, fun _ => none, fun _ => some 7, by simp [Cmd.out, Cmd.view, Prog.run], by simp, rfl, by simp [Cmd.out, Cmd.view, Prog.run]⟩
/-- The memory: command `k` got an answer that an earlier command searched. If the questions of that command are added to its own ("also command j"), the notes are whole again. Coarser, never wrong. -/
theorem borrowed (k : Cmd V) (e0 : Env V) (own first : List (Nat × Option V)) (t1 : ∀ x ∈ own, e0 x.1 = x.2) (t2 : ∀ x ∈ first, e0 x.1 = x.2)
    (all : ∀ c ∈ k.asks e0, (∃ v, (c, v) ∈ own) ∨ ∃ v, (c, v) ∈ first) : Honest k ⟨own ++ first, k.out e0⟩ :=
  ⟨e0, rfl, fun x hx => (List.mem_append.1 hx).elim (t1 x) (t2 x), fun c hc => (all c hc).elim (fun ⟨v, h⟩ => ⟨v, by simp [h]⟩) fun ⟨v, h⟩ => ⟨v, by simp [h]⟩⟩
/-- A body that is asked: with the old body the later command succeeds, with the new one not, though the statement is the same. In Lean: `decide +kernel` through a proof that something ends (`Acc`). -/
theorem body_matters : ∃ (k : Cmd Nat) (old new : Env Nat), Off (· = 1) old new ∧ k.out old ≠ k.out new :=
  ⟨⟨fun _ => true, .ask 1 fun a => .done [(2, a)]⟩, fun _ => none, fun c => if c = 1 then some 0 else none, fun c h => by simp [show c ≠ 1 from h], by simp [Cmd.out, Cmd.view, Prog.run]⟩
end PerDecl
#print axioms PerDecl.rest_stays
#print axioms PerDecl.on_top
#print axioms PerDecl.heads_place
#print axioms PerDecl.replay_right
#print axioms PerDecl.lost_note_breaks
#print axioms PerDecl.body_matters
#print axioms PerDecl.term_guard_fails
