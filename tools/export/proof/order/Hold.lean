/- Held exactly if needed. 31 Dec 2026 (Claude Opus 5.6). Every rule of `hold` has one form: "`q` stays if all of `pre` stay", with a reason (a word at a place, a
line of a file, an attribute). `pre` is the declaration the word stands in and its conditions (the type of `x.foo`, the heading of an instance); empty: it stays by itself. -/
import Agree
namespace Struct.Hold
variable {D : Type}
/-- What the rules `C` hold: the least set. -/
inductive Held (C : (D → Prop) → D → Prop) : D → Prop
  | mk {pre q} : C pre q → (∀ p, pre p → Held C p) → Held C q

/-! ## 1. Safe, not without need, largest -/
/-- **(a) Safe.** `Needs S p q`: with exactly `S` left in the text, `p` needs `q`. Assumed (`covers`): each such need is in the rules. Then nothing that stays needs what is freed. -/
theorem safe {C : (D → Prop) → D → Prop} {Needs : (D → Prop) → D → D → Prop}
    (covers : ∀ S p q, S p → Needs S p q → ∃ pre, C pre q ∧ ∀ x, pre x → S x) {p q} (hp : Held C p) (n : Needs (Held C) p q) : Held C q :=
  let ⟨_, c, h⟩ := covers _ _ _ hp n; .mk c h
/-- A chain of reasons: it begins with a rule that asks for nothing; each next one is held by a rule that asks for the one before, and all else it asks for is held too. -/
inductive Chain (C : (D → Prop) → D → Prop) : List D → D → Prop
  | start {pre q} : C pre q → (∀ p, ¬ pre p) → Chain C [q] q
  | next {pre p q l} : Chain C l p → C pre q → pre p → (∀ x, pre x → Held C x) → Chain C (q :: l) q
/-- **(b) Not held without need:** held exactly if there is a chain. -/
theorem chain {C : (D → Prop) → D → Prop} {q} : Held C q ↔ ∃ l, Chain C l q := by
  constructor
  · intro h; induction h with
    | @mk pre q c h ih =>
      by_cases e : ∃ p, pre p
      · obtain ⟨p, hp⟩ := e; obtain ⟨l, hl⟩ := ih p hp; exact ⟨_, .next hl c hp h⟩
      · exact ⟨_, .start c fun p hp => e ⟨p, hp⟩⟩
  · rintro ⟨l, h⟩; cases h with
    | start c n => exact .mk c fun p hp => (n p hp).elim
    | next _ c _ h => exact .mk c h
/-- A set may go under the rules if no rule for one of it is left with all it asks for. -/
def MayGo (C : (D → Prop) → D → Prop) (F : D → Prop) : Prop := ∀ pre q, C pre q → F q → ∃ p, pre p ∧ F p
/-- **(d) What is freed may go, and every set that may go is part of it.** -/
theorem largest (C : (D → Prop) → D → Prop) : MayGo C (fun q => ¬ Held C q) ∧ ∀ F, MayGo C F → ∀ q, F q → ¬ Held C q := by
  constructor
  · intro pre q c n
    exact Classical.byContradiction fun h => n (.mk c fun p hp => Classical.byContradiction fun np => h ⟨p, hp, np⟩)
  · intro F m q f h; induction h with
    | mk c _ ih => obtain ⟨p, hp, fp⟩ := m _ _ c f; exact ih p hp fp

/-! ## 2. The rules of `Agree` in this form, so the graph says the same -/
variable {H K : Type}
inductive Form (r : Rules D H K) (gone : H → Prop) : (D → Prop) → D → Prop
  | base {q} : r.base q → Form r gone (fun _ => False) q
  | term {p q} : r.term p q → Form r gone (· = p) q
  | word {h q k} : ¬ gone h → r.hits h q k → Form r gone (fun x => r.owner h = some x ∨ r.cond k q x) q
theorem form (r : Rules D H K) (gone : H → Prop) (q : D) : Held (Form r gone) q ↔ Stays r gone q := by
  constructor
  · intro h; induction h with
    | mk c _ ih => cases c with
      | base b => exact .base b
      | term t => exact .term (ih _ rfl) t
      | @word h q k g b => cases o : r.owner h with
        | none => exact .unseen o g b fun c hc => ih c (.inr hc)
        | some p => exact .word o (ih p (.inl o)) g b fun c hc => ih c (.inr hc)
  · intro s; induction s with
    | base b => exact .mk (.base b) fun _ h => h.elim
    | term _ t ih => exact .mk (.term t) fun _ h => h ▸ ih
    | word o _ g b _ ih ic => exact .mk (.word g b) fun x h => h.elim (fun e => by rw [o] at e; cases e; exact ih) (ic x)
    | unseen o g b _ ic => exact .mk (.word g b) fun x h => h.elim (fun e => by simp [o] at e) (ic x)
/-- **(c)** The walk in the graph = held by the rules. -/
theorem graph (r : Rules D H K) (gone : H → Prop) (q : D) : Walk r.Edge r.Root r.Also (Rules.Gone gone) (.decl q) ↔ Held (Form r gone) q :=
  (r.agree gone q).trans (form r gone q).symm

/-! ## 3. The table that the tool writes, and its checker -/
/-- `n` places, `m` rules; rule `c` asks for `ask i`, `i` from `start c` to `start (c+1)`, and holds `to_ c`. `why q`: 0 freed, else its reason + 1; `rank`: the reason's asks have less. -/
structure Tab where (n m : Nat) (start ask to_ why rank : Nat → Nat)
namespace Tab
variable (t : Tab)
def Rule (pre : Nat → Prop) (q : Nat) : Prop := ∃ c, c < t.m ∧ t.to_ c = q ∧ pre = fun p => ∃ i, t.start c ≤ i ∧ i < t.start (c+1) ∧ t.ask i = p
/-- `f` for all of `a, .., a+k-1`. -/
def all (f : Nat → Bool) (a : Nat) : Nat → Bool | 0 => true | k+1 => f a && all f (a+1) k
theorem all_iff {f : Nat → Bool} : ∀ {k a}, all f a k = true ↔ ∀ i, a ≤ i → i < a + k → f i = true
  | 0, a => by simp [all]; intro i h g; omega
  | k+1, a => by
    rw [all, Bool.and_eq_true, all_iff]
    exact ⟨fun ⟨x, y⟩ i h g => if e : i = a then e ▸ x else y i (by omega) (by omega), fun h => ⟨h a (by omega) (by omega), fun i x y => h i (by omega) (by omega)⟩⟩
def asks (f : Nat → Bool) (c : Nat) : Bool := all (fun i => f (t.ask i)) (t.start c) (t.start (c+1) - t.start c)
/-- Closed: a rule whose asks are held holds its goal. Every held one has a reason that asks for earlier held ones. -/
def check : Bool :=
  all (fun c => !t.asks (fun p => t.why p != 0) c || t.why (t.to_ c) != 0) 0 t.m &&
  all (fun q => t.why q == 0 || (decide (t.why q - 1 < t.m) && t.to_ (t.why q - 1) == q && t.asks (fun p => t.why p != 0 && decide (t.rank p < t.rank q) && decide (p < t.n)) (t.why q - 1))) 0 t.n
theorem asks_iff {f : Nat → Bool} {c} : t.asks f c = true ↔ ∀ p, (∃ i, t.start c ≤ i ∧ i < t.start (c+1) ∧ t.ask i = p) → f p = true := by
  rw [asks, all_iff]; constructor
  · rintro h p ⟨i, a, b, rfl⟩; exact h i a (by omega)
  · intro h i a b; exact h _ ⟨i, a, by omega, rfl⟩
/-- **A yes: the table frees exactly what the rules free; each held place has a reason, none is held without one.** -/
theorem check_ok (h : t.check = true) (q : Nat) (hq : q < t.n) : t.why q ≠ 0 ↔ Held t.Rule q := by
  rw [check, Bool.and_eq_true, all_iff, all_iff] at h; obtain ⟨closed, reason⟩ := h
  constructor
  · suffices ∀ k q, t.rank q < k → q < t.n → t.why q ≠ 0 → Held t.Rule q from this _ q (Nat.lt_succ_self _) hq
    intro k; induction k with
    | zero => intro q h; omega
    | succ k ih =>
      intro q hk hq w; have := reason q (by omega) (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, w, false_or] at this
      refine .mk ⟨_, this.1.1, this.1.2, rfl⟩ fun p hp => ?_
      have := (t.asks_iff.1 this.2) p hp
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at this
      exact ih p (by omega) this.2 this.1.1
  · clear hq; intro s; induction s with
    | mk c _ ih =>
      obtain ⟨c, hc, rfl, rfl⟩ := c; have := closed c (by omega) (by omega)
      have a : t.asks (fun p => t.why p != 0) c = true := t.asks_iff.2 fun p hp => by
        simpa using ih p hp
      simpa [a] using this
end Tab

/-! ## 4. What a written name can mean -/
namespace Words
/-- Namespaces that `open` lines can open, as Lean finds them: `open Y` means `Y` below a namespace around the line, below one opened already, or as it stands. -/
inductive Opened (around written : List String → Prop) : List String → Prop
  | root {y} : written y → Opened around written y
  | near {n y} : around n → written y → Opened around written (n ++ y)
  | on {x y} : Opened around written x → written y → Opened around written (x ++ y)
/-- What Lean can take the name `path` for: below a namespace around the place, below an opened one, or as it stands. -/
inductive Lean (space : List String) (around written : List String → Prop) (path : List String) : List String → Prop
  | near {n} : n <+: space → Lean space around written path (n ++ path)
  | opened {x} : Opened around written x → Lean space around written path (x ++ path)
  | root : Lean space around written path path
/-- The tool's rule: an end of what stands before `path` is written in an `open` line of the file. -/
def Loose (space : List String) (written : List String → Prop) (path name : List String) : Prop :=
  ∃ rest, name = rest ++ path ∧ (rest = [] ∨ rest <+: space ∨ ∃ y, y <:+ rest ∧ written y)
/-- **The tool's rule sees all that Lean can mean** (aliases of single names, `export` and `x.foo` have rules of their own). -/
theorem loose_ok {space around written path name} (h : Lean space around written path name) : Loose space written path name := by
  cases h with
  | near h => exact ⟨_, rfl, .inr (.inl h)⟩
  | root => exact ⟨[], rfl, .inl rfl⟩
  | opened h => refine ⟨_, rfl, .inr (.inr ?_)⟩; cases h with
    | root w => exact ⟨_, List.suffix_refl _, w⟩
    | near _ w => exact ⟨_, List.suffix_append _ _, w⟩
    | on _ w => exact ⟨_, List.suffix_append _ _, w⟩
/-- **And it holds without need:** `open Y` in a file without `A` around, and `foo`: the rule says `A.Y.foo`, Lean cannot. -/
theorem loose_too_much : Loose [] (· = ["Y"]) ["foo"] ["A", "Y", "foo"] ∧ ¬ Lean [] (· = []) (· = ["Y"]) ["foo"] ["A", "Y", "foo"] := by
  refine ⟨⟨["A", "Y"], rfl, .inr (.inr ⟨["Y"], ⟨["A"], rfl⟩, rfl⟩)⟩, fun h => ?_⟩
  have key : ∀ x, Opened (· = []) (· = ["Y"]) x → x.head? = some "Y" := by
    intro x h; induction h with
    | root w => subst w; rfl
    | near a w => subst a; subst w; rfl
    | @on x y _ w ih => cases x with | nil => simp at ih | cons a l => simpa using ih
  generalize e : ["A", "Y", "foo"] = m at h
  cases h with
  | @near n h => have : n = [] := by simpa using h
                 subst this; simp at e
  | root => simp at e
  | @opened x h => have := key x h; cases x with
    | nil => simp at this
    | cons a l => simp at this e; exact absurd (this ▸ e.1) (by decide)
/-- One written reason: `rest` stands before `path` in the full name, and is around, or ends in what line `y` opens. -/
def reason (name rest path space y : List String) : Bool := name == rest ++ path && (rest == [] || rest.isPrefixOf space || (y != [] && y.isSuffixOf rest))
theorem reason_ok {name rest path space y written} (h : reason name rest path space y = true) (w : y ≠ [] → written y) : Loose space written path name := by
  simp only [reason, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact ⟨rest, h.1, h.2.elim (·.elim .inl fun h => .inr (.inl (List.isPrefixOf_iff_prefix.1 h))) fun h => .inr (.inr ⟨y, List.isSuffixOf_iff_suffix.1 h.2, w h.1⟩)⟩
end Words
end Struct.Hold
