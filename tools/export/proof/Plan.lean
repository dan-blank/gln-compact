/- When is a finished plan (deletions, merges, citations, moved proofs) safe? The rule, and what it guarantees. 31 Dec 2026 (Claude Opus 5.6).
Grew from an earlier proof about merges alone. The checker that applies this rule: `../src/plan.rs`. Compiled by `check.sh`. Nothing is imported.
The model: a small dependent type theory (functions, sorts, constants) with the typing rules a checker runs, and an environment as a list, newest first.
New here: deletion, two theorems of one statement count as equal, citations up to equal definitions, order of files, `Unchanged`.
Left out: universe parameters, `let`, inductive types and their computation, eta, unfolding of proofs, and all that happens between text and terms. -/
namespace Plans

/-! ## 1. Terms, declarations, environments -/
abbrev Name := Nat
/-- Variables are counted from the innermost binder. -/
inductive Term
  | var (i : Nat) | sort (u : Nat) | const (c : Name) | app (f a : Term) | lam (t b : Term) | pi (t b : Term)
deriving DecidableEq
namespace Term
/-- The constants in it. -/
def names : Term → List Name
  | var _ => [] | sort _ => [] | const c => [c] | app f a => f.names ++ a.names | lam t b => t.names ++ b.names | pi t b => t.names ++ b.names
/-- Rename every constant. This is all that a merge does to a term. -/
def map (m : Name → Name) : Term → Term
  | var i => var i | sort u => sort u | const c => const (m c)
  | app f a => app (f.map m) (a.map m) | lam t b => lam (t.map m) (b.map m) | pi t b => pi (t.map m) (b.map m)
/-- Every constant in it satisfies `p`. -/
def all (p : Name → Bool) : Term → Bool
  | var _ => true | sort _ => true | const c => p c
  | app f a => f.all p && a.all p | lam t b => t.all p && b.all p | pi t b => t.all p && b.all p
/-- Make room for a new variable `k`. -/
def up (k : Nat) : Term → Term
  | var i => var (if i < k then i else i + 1) | sort u => sort u | const c => const c
  | app f a => app (f.up k) (a.up k) | lam t b => lam (t.up k) (b.up (k + 1)) | pi t b => pi (t.up k) (b.up (k + 1))
/-- Put `s` for variable `k`. -/
def put (s : Term) (k : Nat) : Term → Term
  | var i => if i < k then var i else if i = k then s else var (i - 1)
  | sort u => sort u | const c => const c
  | app f a => app (put s k f) (put s k a) | lam t b => lam (put s k t) (put (s.up 0) (k + 1) b) | pi t b => pi (put s k t) (put (s.up 0) (k + 1) b)
end Term
open Term

/-- An axiom (or anything else without a value), a definition, a theorem. -/
inductive Decl
  | ax (type : Term) | df (type value : Term) | th (type proof : Term)
deriving DecidableEq
namespace Decl
def type : Decl → Term | ax t => t | df t _ => t | th t _ => t
def map (m : Name → Name) : Decl → Decl | ax t => ax (t.map m) | df t v => df (t.map m) (v.map m) | th t v => th (t.map m) (v.map m)
def all (p : Name → Bool) : Decl → Bool | ax t => t.all p | df t v => t.all p && v.all p | th t v => t.all p && v.all p
/-- The constants that its text mentions; `says`: without a proof. -/
def names : Decl → List Name | ax t => t.names | df t v => t.names ++ v.names | th t v => t.names ++ v.names
def says : Decl → List Name | ax t => t.names | df t v => t.names ++ v.names | th t _ => t.names
def isTh : Decl → Bool | th .. => true | _ => false
def isAx : Decl → Bool | ax .. => true | _ => false
end Decl

abbrev Env := List (Name × Decl)
def find : Env → Name → Option Decl
  | [], _ => none
  | (n, d) :: E, c => if n = c then some d else find E c
def has (E : Env) (c : Name) : Bool := (find E c).isSome

/-! ## 2. What a type checker does -/
/-- One step of computation anywhere in a term. Only definitions unfold, never theorems. -/
inductive Red (E : Env) : Term → Term → Prop
  | beta (t b a) : Red E (app (lam t b) a) (put a 0 b)
  | delta {c t v} : find E c = some (.df t v) → Red E (const c) v
  | appL {f f'} (a) : Red E f f' → Red E (app f a) (app f' a)
  | appR (f) {a a'} : Red E a a' → Red E (app f a) (app f a')
  | lamL {t t'} (b) : Red E t t' → Red E (lam t b) (lam t' b)
  | lamR (t) {b b'} : Red E b b' → Red E (lam t b) (lam t b')
  | piL {t t'} (b) : Red E t t' → Red E (pi t b) (pi t' b)
  | piR (t) {b b'} : Red E b b' → Red E (pi t b) (pi t b')
inductive Reds (E : Env) : Term → Term → Prop
  | refl (a) : Reds E a a
  | step {a b c} : Red E a b → Reds E b c → Reds E a c
/-- The same up to definitions with the same value under two names, and theorems with the same statement (proofs of one fact count as equal). -/
inductive Same (E : Env) : Term → Term → Prop
  | refl (a) : Same E a a
  | app {f f' a a'} : Same E f f' → Same E a a' → Same E (app f a) (app f' a')
  | lam {t t' b b'} : Same E t t' → Same E b b' → Same E (lam t b) (lam t' b')
  | pi {t t' b b'} : Same E t t' → Same E b b' → Same E (pi t b) (pi t' b')
  | df {c c' t t' v v'} : find E c = some (.df t v) → find E c' = some (.df t' v') → Same E v v' → Same E (const c) (const c')
  | th {c c' t t' v v'} : find E c = some (.th t v) → find E c' = some (.th t' v') → Same E t t' → Same E (const c) (const c')
/-- Equal by computation. -/
def Conv (E : Env) (a b : Term) : Prop := ∃ c d, Reds E a c ∧ Reds E b d ∧ Same E c d

/-- The type of variable `i`, from the types of all variables. -/
def look : List Term → Nat → Option Term
  | [], _ => none
  | t :: _, 0 => some (t.up 0)
  | _ :: Γ, i + 1 => (look Γ i).map (up 0)
def imax (u v : Nat) : Nat := if v = 0 then 0 else max u v

/-- `t` has type `T`, as an algorithm finds it. -/
inductive Infer (E : Env) : List Term → Term → Term → Prop
  | var {Γ i t} : look Γ i = some t → Infer E Γ (var i) t
  | sort (Γ u) : Infer E Γ (sort u) (sort (u + 1))
  | const (Γ) {c d} : find E c = some d → Infer E Γ (const c) d.type
  | app {Γ f a F A A' B} : Infer E Γ f F → Reds E F (pi A B) → Infer E Γ a A' → Conv E A' A → Infer E Γ (app f a) (put a 0 B)
  | lam {Γ t b T B u} : Infer E Γ t T → Reds E T (sort u) → Infer E (t :: Γ) b B → Infer E Γ (lam t b) (pi t B)
  | pi {Γ t b T B u v} : Infer E Γ t T → Reds E T (sort u) → Infer E (t :: Γ) b B → Reds E B (sort v) → Infer E Γ (pi t b) (sort (imax u v))

def IsType (E : Env) (t : Term) : Prop := ∃ T u, Infer E [] t T ∧ Reds E T (sort u)
def HasType (E : Env) (v t : Term) : Prop := ∃ T, Infer E [] v T ∧ Conv E T t
/-- Lean accepts `d` after `E`. -/
def Ok (E : Env) : Decl → Prop | .ax t => IsType E t | .df t v => IsType E t ∧ HasType E v t | .th t v => IsType E t ∧ HasType E v t
/-- **The whole environment compiles**, one declaration after the other. -/
inductive WF : Env → Prop
  | nil : WF []
  | cons {n d E} : find E n = none → Ok E d → WF E → WF ((n, d) :: E)

/-! ## 3. The check of a result: old environment `E`, new environment `N`, new name `m c` of each old `c` -/
/-- `d'` can stand for `d`: the same type after the merges, and for a definition the same value. A theorem is never replaced by an axiom. -/
def agrees (m : Name → Name) (d d' : Decl) : Bool :=
  d'.type = d.type.map m && match d, d' with
    | .df _ v, .df _ v' => v' = v.map m
    | .ax _, .ax _ | .ax _, .th .. | .th .., .th .. => true
    | _, _ => false
/-- Equal terms, where `f` says which constants count as equal. -/
def alike (f : Name → Name → Bool) : Term → Term → Bool
  | var i, var j => i = j | sort i, sort j => i = j | const a, const b => f a b
  | app a b, app c d => alike f a c && alike f b d | lam a b, lam c d => alike f a c && alike f b d | pi a b, pi c d => alike f a c && alike f b d
  | _, _ => false
/-- Equal constants: one name, or equal definitions, or theorems of equal statement; `k`: how deep to look. -/
def twins (E : Env) : Nat → Name → Name → Bool
  | 0, a, b => a = b
  | k + 1, a, b => a = b || match find E a, find E b with
    | some (.df t v), some (.df t' v') => alike (twins E k) t t' && alike (twins E k) v v'
    | some (.th t _), some (.th t' _) => alike (twins E k) t t'
    | _, _ => false
/-- **The citation rule:** the cited theorem says the same once equal definitions are written out. -/
def cites (E : Env) (t : Term) (k : Name) : Bool := (find E k).any fun x => x.isTh && alike (twins E E.length) x.type t
/-- Where the new declaration `n` comes from: an old one with its constants renamed, or a theorem that now cites another one that stands before it. -/
def comes (m : Name → Name) (E R : Env) (n : Name) (d : Decl) : Bool :=
  has E n && m n = n && (E.any (fun r => d = r.2.map m) || match d, find E n with
    | .th t (.const k), some (.th t₀ _) => t = t₀.map m && cites R t k
    | _, _ => false)
/-- Each new declaration comes from an old one and mentions only what stands before it. -/
def ordered (m : Name → Name) (E : Env) : Env → Bool
  | [] => true
  | (n, d) :: R => !has R n && d.all (has R) && comes m E R n d && ordered m E R
/-- **The check of a result.** -/
def fits (m : Name → Name) (E N : Env) : Bool := ordered m E N && E.all fun r => (find N (m r.1)).all (agrees m r.2)

/-! ## 4. Renaming goes through every rule -/
section
variable {m : Name → Name} {p q : Name → Bool}
theorem map_up (t : Term) (k) : (t.up k).map m = (t.map m).up k := by induction t generalizing k <;> simp_all [up, map]
theorem map_put (t s : Term) (k) : (put s k t).map m = put (s.map m) k (t.map m) := by
  induction t generalizing k s <;> simp_all [put, map, map_up]
  repeat' split
  all_goals simp [map]
theorem all_up (t : Term) (k) : (t.up k).all p = t.all p := by induction t generalizing k <;> simp_all [up, all]
theorem all_put (t s : Term) (k) (ht : t.all p) (hs : s.all p) : (put s k t).all p := by
  induction t generalizing k s <;> simp_all [put, all, all_up]
  repeat' split
  all_goals simp_all [all]
theorem all_map (t : Term) : (t.map m).all p = t.all fun c => p (m c) := by induction t <;> simp_all [map, all]
theorem all_and (t : Term) (hp : t.all p) (hq : t.all q) : t.all fun c => p c && q c := by induction t <;> simp_all [all]
theorem all_mono (h : ∀ c, p c → q c) (t : Term) (hp : t.all p) : t.all q := by induction t <;> simp_all [all]
theorem map_fixed (t : Term) (h : t.all fun c => m c = c) : t.map m = t := by induction t <;> simp_all [map, all]

/-- On the constants in `A`, which mention only constants in `A`, `N` has the renamed copy of what `E` has. -/
def Copy (m : Name → Name) (A : Name → Bool) (E N : Env) : Prop := ∀ c d, A c → find E c = some d →
  d.type.all A ∧ (∃ d', find N (m c) = some d' ∧ d'.type = d.type.map m) ∧ (∀ t v, d = .df t v → v.all A ∧ ∃ t', find N (m c) = some (.df t' (v.map m)))
  ∧ ∀ t v, d = .th t v → ∃ v', find N (m c) = some (.th (t.map m) v')

variable {A : Name → Bool} {E N : Env} (h : Copy m A E N)
include h
theorem red_map {a b} (r : Red E a b) (ha : a.all A) : Red N (a.map m) (b.map m) ∧ b.all A := by
  induction r with
  | beta t b a => simp only [all, Bool.and_eq_true] at ha; exact ⟨map_put b a 0 ▸ .beta .., all_put _ _ _ ha.1.2 ha.2⟩
  | delta e => obtain ⟨hv, t', e'⟩ := (h _ _ ha e).2.2.1 _ _ rfl; exact ⟨.delta e', hv⟩
  | _ => simp only [all, Bool.and_eq_true] at ha; simp_all [map, all]; constructor <;> simp_all
theorem reds_map {a b} (r : Reds E a b) (ha : a.all A) : Reds N (a.map m) (b.map m) ∧ b.all A := by
  induction r with
  | refl => exact ⟨.refl _, ha⟩
  | step s _ ih => have s := red_map h s ha; exact ⟨.step s.1 (ih s.2).1, (ih s.2).2⟩
theorem same_map {a b} (s : Same E a b) (ha : a.all A) (hb : b.all A) : Same N (a.map m) (b.map m) := by
  induction s with
  | refl => exact .refl _
  | df e e' _ ih =>
    obtain ⟨v, _, f⟩ := (h _ _ ha e).2.2.1 _ _ rfl; obtain ⟨v', _, f'⟩ := (h _ _ hb e').2.2.1 _ _ rfl
    exact .df f f' (ih v v')
  | th e e' _ ih =>
    obtain ⟨_, f⟩ := (h _ _ ha e).2.2.2 _ _ rfl; obtain ⟨_, f'⟩ := (h _ _ hb e').2.2.2 _ _ rfl
    exact .th f f' (ih (h _ _ ha e).1 (h _ _ hb e').1)
  | app _ _ i j => simp only [all, Bool.and_eq_true] at ha hb; exact .app (i ha.1 hb.1) (j ha.2 hb.2)
  | lam _ _ i j => simp only [all, Bool.and_eq_true] at ha hb; exact .lam (i ha.1 hb.1) (j ha.2 hb.2)
  | pi _ _ i j => simp only [all, Bool.and_eq_true] at ha hb; exact .pi (i ha.1 hb.1) (j ha.2 hb.2)
theorem conv_map {a b} : Conv E a b → a.all A → b.all A → Conv N (a.map m) (b.map m) :=
  fun ⟨_, _, r, s, e⟩ ha hb => ⟨_, _, (reds_map h r ha).1, (reds_map h s hb).1, same_map h e (reds_map h r ha).2 (reds_map h s hb).2⟩
omit h in
theorem look_map {Γ i t} (e : look Γ i = some t) (hΓ : ∀ x ∈ Γ, x.all A) : look (Γ.map (map m)) i = some (t.map m) ∧ t.all A := by
  induction Γ generalizing i t with
  | nil => simp [look] at e
  | cons x Γ ih =>
    cases i with
    | zero => simp only [look, Option.some.injEq] at e; subst e; exact ⟨by simp [look, map_up], by simp_all [all_up]⟩
    | succ i =>
      simp only [look, Option.map_eq_some_iff] at e; obtain ⟨y, e, rfl⟩ := e
      have := ih e fun x hx => hΓ x (.tail _ hx)
      exact ⟨by simp [look, this.1, map_up], by simp [all_up, this.2]⟩
/-- **Typing survives the merge.** -/
theorem infer_map {Γ t T} (i : Infer E Γ t T) (ht : t.all A) (hΓ : ∀ x ∈ Γ, x.all A) : Infer N (Γ.map (map m)) (t.map m) (T.map m) ∧ T.all A := by
  induction i with
  | var e => have := look_map (m := m) e hΓ; exact ⟨.var this.1, this.2⟩
  | sort Γ u => exact ⟨.sort .., rfl⟩
  | const Γ e => obtain ⟨h1, ⟨d', e', h2⟩, -⟩ := h _ _ ht e; exact ⟨h2 ▸ .const _ e', h1⟩
  | app _ r _ c ihf iha =>
    simp only [all, Bool.and_eq_true] at ht
    have hf := ihf ht.1 hΓ; have ha := iha ht.2 hΓ; have r := reds_map h r hf.2
    have hB := r.2; simp only [all, Bool.and_eq_true] at hB
    exact ⟨map_put .. ▸ .app hf.1 r.1 ha.1 (conv_map h c ha.2 hB.1), all_put _ _ _ hB.2 ht.2⟩
  | lam _ r _ iht ihb =>
    simp only [all, Bool.and_eq_true] at ht
    have h1 := iht ht.1 hΓ; have h2 := ihb ht.2 (by simp_all)
    exact ⟨.lam h1.1 (reds_map h r h1.2).1 h2.1, by simp [all, ht.1, h2.2]⟩
  | pi _ r _ s iht ihb =>
    simp only [all, Bool.and_eq_true] at ht
    have h1 := iht ht.1 hΓ; have h2 := ihb ht.2 (by simp_all)
    exact ⟨.pi h1.1 (reds_map h r h1.2).1 h2.1 (reds_map h s h2.2).1, rfl⟩
theorem isType_map {t} : IsType E t → t.all A → IsType N (t.map m) := fun ⟨_, _, i, r⟩ ht =>
  have i := infer_map h i ht (by simp); ⟨_, _, i.1, (reds_map h r i.2).1⟩
theorem hasType_map {v t} : HasType E v t → v.all A → t.all A → HasType N (v.map m) (t.map m) := fun ⟨_, i, c⟩ hv ht =>
  have i := infer_map h i hv (by simp); ⟨_, i.1, conv_map h c i.2 ht⟩
end

/-! ## 5. An accepted plan compiles -/
theorem closed_of_infer {E Γ t T} (i : Infer E Γ t T) : t.all (has E) := by induction i <;> simp_all [all, has]
theorem closed_of_ok {E d} : Ok E d → d.all (has E) := by
  cases d <;> simp only [Ok, Decl.all, Bool.and_eq_true] <;> intro h
  · exact let ⟨_, _, i, _⟩ := h; closed_of_infer i
  all_goals exact let ⟨⟨_, _, i, _⟩, _, j, _⟩ := h; ⟨closed_of_infer i, closed_of_infer j⟩
theorem Decl.all_mono {p q : Name → Bool} (h : ∀ c, p c → q c) (d : Decl) (hd : d.all p) : d.all q := by
  cases d <;> simp_all [Decl.all] <;> grind [Plans.all_mono]
theorem Decl.type_all {p : Name → Bool} {d : Decl} (h : d.all p) : d.type.all p := by cases d <;> simp_all [Decl.all, Decl.type]
/-- What an older part of an environment has, the whole has. -/
theorem find_cons {n d E c x} (hn : find E n = none) (h : find E c = some x) : find ((n, d) :: E) c = some x := by
  simp only [find]; split <;> simp_all
theorem has_cons {n d E c} (h : has E c) : has ((n, d) :: E) c := by simp only [has, find]; split <;> simp_all [has]

/-- In an environment that compiles, each declaration compiles after an older part. -/
theorem WF.older {E} (w : WF E) {c d} (e : find E c = some d) : ∃ R, WF R ∧ Ok R d ∧ ∀ c d, find R c = some d → find E c = some d := by
  induction w with
  | nil => simp [find] at e
  | cons hn ok w ih =>
    simp only [find] at e; split at e
    · cases e; exact ⟨_, w, ok, fun _ _ => find_cons hn⟩
    · obtain ⟨R, h1, h2, h3⟩ := ih e; exact ⟨R, h1, h2, fun _ _ h => find_cons hn (h3 _ _ h)⟩
/-- ... and mentions only what is there. -/
theorem WF.closed {E} (w : WF E) {c} {d : Decl} (e : find E c = some d) : d.all (has E) := by
  obtain ⟨R, -, ok, h⟩ := w.older e
  exact Decl.all_mono (fun c hc => by simp only [has, Option.isSome_iff_exists] at *; exact hc.imp (h c)) d (closed_of_ok ok)
theorem ordered_closed {m E N} (h : ordered m E N) {c d} (e : find N c = some d) : d.all (has N) := by
  induction N with
  | nil => simp [find] at e
  | cons r N ih =>
    simp only [ordered, Bool.and_eq_true] at h; simp only [find] at e; split at e
    · cases e; exact Decl.all_mono (fun _ => has_cons) _ h.1.1.2
    · exact Decl.all_mono (fun _ => has_cons) _ (ih h.2 e)

theorem mem_of_find {E : Env} {c d} (e : find E c = some d) : (c, d) ∈ E := by
  induction E with
  | nil => simp [find] at e
  | cons r E ih =>
    simp only [find] at e; split at e
    · subst c; cases e; exact .head _
    · exact .tail _ (ih e)
theorem find_of_mem {E : Env} (w : WF E) {c d} (e : (c, d) ∈ E) : find E c = some d := by
  induction w with
  | nil => cases e
  | cons hn _ _ ih =>
    cases e with
    | head => simp [find]
    | tail _ e => exact find_cons hn (ih e)
theorem alike_same {E} {f : Name → Name → Bool} (h : ∀ a b, f a b → Same E (const a) (const b)) : ∀ s t, alike f s t → Same E s t := by
  intro s; induction s <;> intro t ht <;> cases t <;> simp only [alike, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at ht
  · subst ht; exact .refl _
  · subst ht; exact .refl _
  · exact h _ _ ht
  · rename_i i j _ _; exact .app (i _ ht.1) (j _ ht.2)
  · rename_i i j _ _; exact .lam (i _ ht.1) (j _ ht.2)
  · rename_i i j _ _; exact .pi (i _ ht.1) (j _ ht.2)
theorem twins_same {E} (k) : ∀ a b, twins E k a b → Same E (const a) (const b) := by
  induction k with
  | zero => intro a b h; simp only [twins, decide_eq_true_eq] at h; subst h; exact .refl _
  | succ k ih =>
    intro a b h
    simp only [twins, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact .refl _
    · split at h
      · rename_i e e'; simp only [Bool.and_eq_true] at h; exact .df e e' (alike_same ih _ _ h.2)
      · rename_i e e'; exact .th e e' (alike_same ih _ _ h)
      · cases h

/-- What the second test of `fits` gives. -/
def Agree (m : Name → Name) (E N : Env) : Prop := ∀ c d d', find E c = some d → find N (m c) = some d' → agrees m d d'
variable {m : Name → Name} {E N : Env}
theorem agree_of_fits (h : fits m E N) : Agree m E N := fun _ _ _ e e' => by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at h; exact h.2 _ (mem_of_find e) _ e'
theorem ordered_of_fits (h : fits m E N) : ordered m E N := by simp only [fits, Bool.and_eq_true] at h; exact h.1

/-- The heart: if the twins agree and the order is right, the new environment compiles. -/
theorem wf_of_ordered (w : WF E) (ho : ordered m E N) (ha : Agree m E N) : WF N := by
  induction N with
  | nil => exact .nil
  | cons r N ih =>
    obtain ⟨n, d⟩ := r
    simp only [ordered, Bool.and_eq_true, has, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ho
    obtain ⟨⟨⟨hn, hd⟩, hc⟩, ho⟩ := ho
    have ha' : Agree m E N := fun c d d' e e' => ha c d d' e (find_cons hn e')
    refine .cons hn ?_ (ih ho ha')
    have hd : d.all (has N) := hd
    -- for each old declaration: what is before it and still there under its new name is copied
    have key : ∀ {c d₀}, find E c = some d₀ → ∃ A : Name → Bool, ∃ R, Copy m A R N ∧ Ok R d₀ ∧ d₀.all (has R) ∧
        ∀ {t : Term}, t.all (has R) → (t.map m).all (has N) → t.all A := by
      intro c d₀ e₀
      obtain ⟨R, wR, ok, hR⟩ := w.older e₀
      let A : Name → Bool := fun c => has R c && has N (m c)
      have inA : ∀ {t : Term}, t.all (has R) → (t.map m).all (has N) → t.all A := fun h1 h2 => all_and _ h1 (all_map _ ▸ h2)
      refine ⟨A, R, ?_, ok, closed_of_ok ok, inA⟩
      intro c x hA e
      simp only [A, Bool.and_eq_true] at hA
      obtain ⟨x', e'⟩ := Option.isSome_iff_exists.1 hA.2
      have ag := ha' c x x' (hR _ _ e) e'
      have c1 := wR.closed e; have c2 := ordered_closed ho e'
      simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at ag
      refine ⟨inA (Decl.type_all c1) (ag.1 ▸ Decl.type_all c2), ⟨x', e', ag.1⟩, fun t v hx => ?_, fun t v hx => ?_⟩
      · subst hx
        cases x' with
        | df t' v' =>
          have hv : v' = v.map m := by simpa using ag.2
          subst hv; simp only [Decl.all, Bool.and_eq_true] at c1 c2
          exact ⟨inA c1.2 c2.2, t', e'⟩
        | _ => simp at ag
      · subst hx
        cases x' with
        | th t' v' => have ht := ag.1; simp only [Decl.type] at ht; exact ⟨v', ht ▸ e'⟩
        | _ => simp at ag
    simp only [comes, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨-, hc⟩ := hc
    rcases hc with ⟨⟨c, d₀⟩, mem, rfl⟩ | hc
    · obtain ⟨A, R, copy, ok, c0, inA⟩ := key (find_of_mem w mem)
      cases d₀ <;> simp only [Decl.map, Decl.all, Ok, Bool.and_eq_true] at *
      · exact isType_map copy ok (inA c0 hd)
      all_goals exact ⟨isType_map copy ok.1 (inA c0.1 hd.1), hasType_map copy ok.2 (inA c0.2 hd.2) (inA c0.1 hd.1)⟩
    · split at hc
      · rename_i t k t₀ p₀ e₀ _
        obtain ⟨A, R, copy, ok, c0, inA⟩ := key e₀
        simp only [cites, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hc
        obtain ⟨rfl, x, ex, -, tx⟩ := hc
        simp only [Decl.all, Ok, Bool.and_eq_true] at c0 hd ok ⊢
        exact ⟨isType_map copy ok.1 (inA c0.1 hd.1), x.type, .const _ ex, _, _, .refl _, .refl _, alike_same (twins_same _) _ _ tx⟩
      · cases hc
theorem wf_of_fits (w : WF E) (h : fits m E N) : WF N := wf_of_ordered w (ordered_of_fits h) (agree_of_fits h)

/-! ## 6. Deletion -/
theorem map_id (t : Term) : t.map id = t := map_fixed t (by induction t <;> simp_all [all])
theorem Decl.map_id (d : Decl) : d.map id = d := by cases d <;> simp [Decl.map, Plans.map_id]
theorem find_filter (keep : Name → Bool) (E : Env) (c) : find (E.filter fun r => keep r.1) c = if keep c then find E c else none := by
  induction E with
  | nil => simp [find]
  | cons r E ih =>
    simp only [List.filter_cons]; split
    · simp only [find, ih]; split <;> simp_all
    · simp only [ih, find]; by_cases h1 : keep c <;> by_cases h2 : r.1 = c <;> simp_all
/-- **Deleting is safe exactly when nothing kept names something deleted.** -/
theorem delete_iff (w : WF E) (keep : Name → Bool) :
    WF (E.filter fun r => keep r.1) ↔ ∀ n d, find E n = some d → keep n → d.all keep := by
  constructor
  · intro w' n d e k
    have := w'.closed (c := n) (d := d) (by rw [find_filter, ite_eq_left k, e])
    refine d.all_mono (fun c hc => ?_) this
    simp only [has, find_filter] at hc; split at hc <;> simp_all
  · intro h
    induction w with
    | nil => exact .nil
    | @cons n d E hn ok w ih =>
      have ih := ih fun c d e => h c d (find_cons hn e)
      simp only [List.filter_cons]; split
      · rename_i k
        refine .cons (by rw [find_filter]; split <;> simp_all) ?_ ih
        have hd := h n d (by simp [find]) k
        have copy : Copy id keep E (E.filter fun r => keep r.1) := by
          intro c x hc e
          have hx := h c x (find_cons hn e) hc
          have e' : find (E.filter fun r => keep r.1) (id c) = some x := by rw [id, find_filter, ite_eq_left hc, e]
          refine ⟨Decl.type_all hx, ⟨x, e', (Plans.map_id _).symm⟩, ?_, ?_⟩ <;> rintro t v rfl
          · simp only [Decl.all, Bool.and_eq_true] at hx; exact ⟨hx.2, t, by rw [Plans.map_id]; exact e'⟩
          · exact ⟨v, by rw [Plans.map_id]; exact e'⟩
        cases d <;> simp only [Decl.all, Ok, Bool.and_eq_true] at *
        · simpa [Plans.map_id] using isType_map copy ok hd
        all_goals exact ⟨by simpa [Plans.map_id] using isType_map copy ok.1 hd.1, by simpa [Plans.map_id] using hasType_map copy ok.2 hd.2 hd.1⟩
      · exact ih

/-! ## 7. A plan, and what it makes -/
/-- `into (a, b)`: `b` stands for `a`, which goes. `cites (a, b)`: the proof of `a` is now `b`. `moved (a, q)`: `a` gets the proof of `q`, stands in its place, and `q` goes.
`drop`: deleted. -/
structure Plan where
  into : List (Name × Name) := []
  cites : List (Name × Name) := []
  moved : List (Name × Name) := []
  drop : List Name := []
def look? (l : List (Name × Name)) (c : Name) : Option Name := (l.find? (·.1 = c)).map (·.2)
def times (f : Name → Name) : Nat → Name → Name | 0, c => c | k + 1, c => times f k (f c)
namespace Plan
variable (p : Plan) (E : Env)
def links : List (Name × Name) := p.into ++ p.moved.map fun r => (r.2, r.1)
/-- The new name of `c`: along the rows to the end. -/
def new (c : Name) : Name := times (fun c => (look? p.links c).getD c) p.links.length c
def stays (c : Name) : Bool := p.new c = c && !p.drop.contains c
def decl (n : Name) (d : Decl) : Decl :=
  match look? p.cites n, look? p.moved n with
  | some k, _ => .th (d.type.map p.new) (.const (p.new k))
  | _, some q => ((find E q).getD d).map p.new
  | _, _ => d.map p.new
/-- **What the plan makes of `E`**, in the old order. -/
def after : Env := E.filterMap fun r => if p.stays r.1 then some (r.1, p.decl E r.1 r.2) else none
/-- Which are ready: those that mention nothing that still waits. -/
def rounds : Nat → Env → Env → Env × Env
  | 0, wait, done => (wait, done)
  | k + 1, wait, done =>
    let ready := wait.filter fun r => r.2.names.all fun c => !has wait c
    if ready.isEmpty then (wait, done) else rounds k (wait.filter fun r => !r.2.names.all fun c => !has wait c) (ready ++ done)
/-- The new environment, each after what it mentions; and what is left over because it stands in a circle. -/
def sorted : Env × Env := rounds (p.after E).length (p.after E) []
end Plan

/-- Where a declaration stands: file and line. `imports`: `(f, g)`: file `f` needs file `g`. -/
structure Files where
  place : List (Name × Nat × Nat)
  imports : List (Nat × Nat)
def Files.at (F : Files) (c : Name) : Nat × Nat := ((F.place.find? (·.1 = c)).map (·.2)).getD (0, 0)
/-- `a` with the proof of `q` stands where `q` stood. -/
def Files.moved (F : Files) (p : Plan) (c : Name) : Nat × Nat := F.at ((look? p.moved c).getD c)
/-- Which file needs which after the plan, the old imports included. -/
def needs (F : Files) (p : Plan) (N : Env) : List (Nat × Nat) :=
  F.imports ++ N.flatMap fun r => (r.2.names.map fun c => ((F.moved p r.1).1, (F.moved p c).1)).filter fun e => e.1 ≠ e.2
/-- How far a file is from the bottom: `k` rounds of "one more than the highest that it needs". -/
def height (edges : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => let h := height edges k; (edges.flatMap fun e => [e.1, e.2]).eraseDups.map fun f =>
      (f, (edges.filter (·.1 = f)).foldl (fun n e => max n (((h.find? (·.1 = e.2)).map (·.2)).getD 0 + 1)) 0)
def rank (edges : List (Nat × Nat)) (f : Nat) : Nat := (((height edges (edges.flatMap fun e => [e.1, e.2]).eraseDups.length).find? (·.1 = f)).map (·.2)).getD 0
/-- No circle of files: every need goes down. -/
def acyclic (edges : List (Nat × Nat)) : Bool := let h := rank edges; edges.all fun e => h e.2 < h e.1
/-- In one file, what is used stands higher up. -/
def inFile (F : Files) (p : Plan) (N : Env) : Bool :=
  N.all fun r => r.2.names.all fun c => (F.moved p c).1 ≠ (F.moved p r.1).1 || decide ((F.moved p c).2 < (F.moved p r.1).2)

/-- The frozen theorems and all that they reach: through statements, and through the values of definitions; not through proofs. `E` is newest first, so one pass is enough. -/
def cone (E : Env) (frozen : List Name) : List Name := E.foldl (fun C r => if C.contains r.1 then C ++ r.2.says else C) frozen

/-! ## 8. The rule -/
/-- What can be wrong with a plan, test by test, as the Rust checker says it; `true` is an alarm. -/
structure Alarms where
  unknown : Bool     -- a row names something that is not there
  twice : Bool       -- two rows want different things of one declaration
  gone : Bool        -- what should stand in for another one goes itself, or rows lead in a circle
  differ : Bool      -- the twins, or a theorem and the one it cites, do not say the same
  deleted : Bool     -- something kept names something deleted
  circle : Bool      -- declarations in a circle
  files : Bool       -- files in a circle, or in a file something stands before what it uses
  frozen : Bool      -- a frozen theorem or a definition that it reaches would change
deriving DecidableEq, Repr
def Alarms.any (a : Alarms) : Bool := a.unknown || a.twice || a.gone || a.differ || a.deleted || a.circle || a.files || a.frozen

def dup (l : List Name) : Bool := l.eraseDups.length != l.length
def isKind (E : Env) (f : Decl → Bool) (c : Name) : Bool := (find E c).any f
def alarms (p : Plan) (frozen : List Name) (F : Files) (E : Env) : Alarms :=
  let N := p.after E
  let E' : Env := E.map fun r => (r.1, r.2.map p.new)
  let same := fun a b => match find E a, find E b with | some d, some d' => agrees p.new d (d'.map p.new) | _, _ => true
  let goes := p.links.map (·.1) ++ p.drop
  let changed := p.cites.map (·.1) ++ p.moved.map (·.1)
  { unknown := !((p.links ++ p.cites).all fun r => has E r.1 && has E r.2) || !p.drop.all (has E)
    twice := dup goes || dup changed || changed.any goes.contains
    gone := !((p.links ++ p.cites).all fun r => p.stays (p.new r.2)) || !p.links.all fun r => p.new r.1 != r.1
    differ := !p.links.all (fun r => same r.1 r.2) || !p.moved.all (fun r => !isKind E Decl.isAx r.2 || isKind E Decl.isAx r.1) || !p.cites.all fun r => isKind E Decl.isTh r.1 && (find E' r.1).any fun d => cites E' d.type r.2
    deleted := N.any fun r => r.2.names.any p.drop.contains
    circle := !(p.sorted E).1.isEmpty
    files := !inFile F p N || !acyclic (needs F p N)
    frozen := !(cone E frozen).all fun c => has E c && p.stays c && (!changed.contains c || isKind E Decl.isTh c) }
/-- The end check on the finished environment, from which the theorems below follow. -/
def certified (p : Plan) (frozen : List Name) (F : Files) (E N : Env) : Bool :=
  fits p.new E N && inFile F p N && acyclic (needs F p N) &&
    (frozen.all (cone E frozen).contains && (cone E frozen).all fun c => has N c && p.new c = c &&
      (find E c).all fun d => d.says.all (cone E frozen).contains && (!d.isAx || isKind N Decl.isAx c))
/-- **The rule.** -/
def accepts (p : Plan) (frozen : List Name) (F : Files) (E : Env) : Bool := !(alarms p frozen F E).any && certified p frozen F E (p.sorted E).2

/-! ## 9. What an accepted plan guarantees -/
section
variable {p q : Plan} {frozen fr' : List Name} {F F' : Files} {E : Env}
theorem certified_of (h : accepts p frozen F E) : certified p frozen F E (p.sorted E).2 := by simp only [accepts, Bool.and_eq_true] at h; exact h.2
theorem fits_of (h : accepts p frozen F E) : fits p.new E (p.sorted E).2 := by have := certified_of h; simp only [certified, Bool.and_eq_true] at this; exact this.1.1.1
/-- **(1) If the old environment compiles and the plan is accepted, the new one compiles**: deletions, merges, citations and moved proofs in one plan. -/
theorem plan_ok (w : WF E) (h : accepts p frozen F E) : WF (p.sorted E).2 := wf_of_fits w (fits_of h)
/-- **(2) One plan after the other,** each checked on what is there then: delete, then merge, or merge, then delete. -/
theorem plans_ok (w : WF E) (h : accepts p frozen F E) (h' : accepts q fr' F' (p.sorted E).2) : WF (q.sorted (p.sorted E).2).2 := plan_ok (plan_ok w h) h'
/-- **(3) Files stay in order:** they can be numbered so that every import, old or new, goes down, and each declaration mentions only what stands higher up in its
file or in a file that it may import. -/
theorem files_ok (h : accepts p frozen F E) : ∃ rank : Nat → Nat, (∀ e ∈ F.imports, rank e.2 < rank e.1) ∧
    ∀ r ∈ (p.sorted E).2, ∀ c ∈ r.2.names, rank (F.moved p c).1 < rank (F.moved p r.1).1 ∨
      (F.moved p c).1 = (F.moved p r.1).1 ∧ (F.moved p c).2 < (F.moved p r.1).2 := by
  have h := certified_of h; simp only [certified, Bool.and_eq_true] at h
  have ha := h.1.2; have hi := h.1.1.2
  simp only [acyclic, List.all_eq_true, decide_eq_true_eq] at ha
  refine ⟨rank (needs F p (p.sorted E).2), fun e he => ha e (by simp [needs, he]), fun r hr c hc => ?_⟩
  by_cases e : (F.moved p c).1 = (F.moved p r.1).1
  · simp only [inFile, List.all_eq_true] at hi
    exact .inr ⟨e, by simpa [e] using hi r hr c hc⟩
  · refine .inl (ha ((F.moved p r.1).1, (F.moved p c).1) ?_)
    simp only [needs, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map]
    exact .inr ⟨r, hr, ⟨c, hc, rfl⟩, by simpa using fun x => e x.symm⟩

/-- What `f` reaches: through statements and through the values of definitions, not through proofs. -/
inductive Reach (E : Env) (f : Name) : Name → Prop
  | self : Reach E f f
  | step {c d k} : Reach E f c → find E c = some d → k ∈ d.says → Reach E f k
/-- **Unchanged:** `f` and all that it reaches are still there under the same name, with the same type, letter for letter; what is not a theorem is the same altogether.
Only proofs may differ. -/
def Unchanged (E N : Env) (f : Name) : Prop := ∀ c, Reach E f c → ∃ d d', find E c = some d ∧ find N c = some d' ∧ d'.type = d.type ∧ (d.isTh = false → d' = d)
theorem all_of_names {P : Name → Bool} (t : Term) (h : ∀ c ∈ t.names, P c) : t.all P := by
  induction t <;> simp_all [Term.names, all]
theorem has_of_ordered {m E N c} (h : ordered m E N) (hc : has N c) : has E c := by
  induction N with
  | nil => simp [has, find] at hc
  | cons r N ih =>
    simp only [ordered, comes, Bool.and_eq_true] at h
    by_cases e : r.1 = c
    · exact e ▸ h.1.2.1.1
    · exact ih h.2 (by simpa [has, find, e] using hc)
/-- **(4) The frozen theorems are unchanged.** -/
theorem frozen_ok (h : accepts p frozen F E) {f} (hf : f ∈ frozen) : Unchanged E (p.sorted E).2 f := by
  have ho := ordered_of_fits (fits_of h); have hag := agree_of_fits (fits_of h)
  have h := certified_of h; simp only [certified, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at h
  obtain ⟨-, h1, h2⟩ := h
  generalize (p.sorted E).2 = N at *
  have inC : ∀ c, Reach E f c → (cone E frozen).contains c := by
    intro c r; induction r with
    | self => exact h1 f hf
    | step _ e hk ih => exact ((h2 _ (by simpa using ih)).2 _ e).1 _ hk
  intro c r
  obtain ⟨⟨hN, hm⟩, h3⟩ := h2 c (by simpa using inC c r)
  have hm : p.new c = c := by simpa using hm
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 (has_of_ordered ho hN)
  obtain ⟨d', e'⟩ := Option.isSome_iff_exists.1 hN
  have ag := hag c d d' e (hm.symm ▸ e')
  have fix : ∀ t : Term, (∀ k ∈ t.names, k ∈ d.says) → t.map p.new = t := fun t ht => map_fixed t (all_of_names t fun k hk => by
    have := (h2 k (by simpa using (h3 d e).1 k (ht k hk))).1.2; simpa using this)
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at ag
  have ty : d'.type = d.type := by rw [ag.1]; exact fix _ (by cases d <;> simp_all [Decl.says, Decl.type])
  refine ⟨d, d', e, e', ty, fun hth => ?_⟩
  have ax := (h3 d e).2
  cases d with
  | th => simp [Decl.isTh] at hth
  | ax t =>
    have ax : isKind N Decl.isAx c := by simpa [Decl.isAx] using ax
    simp only [isKind, e', Option.any_some] at ax
    cases d' <;> simp only [Decl.isAx, Bool.false_eq_true] at ax
    simp only [Decl.type] at ty; rw [ty]
  | df t v => 
    have hv := fix v (by intro k hk; simp [Decl.says, hk])
    have ag := ag.2
    cases d' <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at ag
    simp only [Decl.type] at ty; rw [ty, ag, hv]
end

/-! ## 10. Examples: no theorem above is true for an empty reason -/
section Examples
/-- `0`: an axiom `T : Prop`; `6`: an axiom `T`. `1`, `2`: two copies of one definition of `T`. `3`, `4`: a lemma about each. `5`: a theorem that uses `3`; `7`: used by nobody. -/
def before : Env := [(7, .th (const 1) (const 3)), (5, .th (const 1) (const 3)), (4, .th (const 2) (const 6)), (3, .th (const 1) (const 6)),
  (2, .df (sort 0) (const 0)), (1, .df (sort 0) (const 0)), (6, .ax (const 0)), (0, .ax (sort 0))]
/-- It compiles, so the theorems have something to speak about. -/
theorem before_wf : WF before := by
  have r : ∀ {E : Env} {a}, Reds E a a := .refl _
  have ty : ∀ {E : Env} {c d}, find E c = some d → d.type = sort 0 → IsType E (const c) := fun e h => ⟨_, 0, .const _ e, h ▸ r⟩
  have un : ∀ {E : Env} {c}, find E c = some (.df (sort 0) (const 0)) → Conv E (const 0) (const c) := fun e => ⟨_, _, r, .step (.delta e) r, .refl _⟩
  have s : ∀ {E : Env}, IsType E (sort 0) := ⟨_, 1, .sort .., r⟩
  have v : ∀ {E : Env}, find E 0 = some (.ax (sort 0)) → HasType E (const 0) (sort 0) := fun e => ⟨_, .const _ e, _, _, r, r, .refl _⟩
  refine .cons rfl ⟨ty (d := .df (sort 0) (const 0)) rfl rfl, _, .const _ (d := .th (const 1) (const 6)) rfl, _, _, r, r, .refl _⟩ <|
    .cons rfl ⟨ty (d := .df (sort 0) (const 0)) rfl rfl, _, .const _ (d := .th (const 1) (const 6)) rfl, _, _, r, r, .refl _⟩ <|
    .cons rfl ⟨ty (d := .df (sort 0) (const 0)) rfl rfl, _, .const _ (d := .ax (const 0)) rfl, un rfl⟩ <|
    .cons rfl ⟨ty (d := .df (sort 0) (const 0)) rfl rfl, _, .const _ (d := .ax (const 0)) rfl, un rfl⟩ <|
    .cons rfl ⟨s, v rfl⟩ <| .cons rfl ⟨s, v rfl⟩ <| .cons rfl (ty (d := .ax (sort 0)) rfl rfl) <| .cons rfl s .nil
/-- Files 0, 1, 2, each importing the one before. -/
def F : Files := ⟨[(0, 0, 1), (6, 0, 2), (1, 0, 3), (2, 0, 4), (3, 1, 1), (4, 1, 2), (5, 2, 1), (7, 2, 2)], [(2, 1), (1, 0)]⟩
/-- Merge both pairs and delete `7`: accepted with `5` frozen? No: its statement says `1`, which would become `2`. -/
example : alarms { into := [(3, 4), (1, 2)], drop := [7] } [5] F before = ⟨false, false, false, false, false, false, false, true⟩ := by decide +kernel
/-- The other way round `1` stays: accepted, and `5` is still there. -/
def good : Plan := { into := [(4, 3), (2, 1)], drop := [7] }
theorem good_ok : accepts good [5] F before := by decide +kernel
example : WF (good.sorted before).2 ∧ Unchanged before (good.sorted before).2 5 ∧ (good.sorted before).2.map (·.1) = [5, 3, 1, 6, 0] :=
  ⟨plan_ok before_wf good_ok, frozen_ok good_ok (.head _), by decide +kernel⟩
/-- The wider citation: `4` cites `3`, though one says `2` and the other `1`. A merge of the lemmas alone is refused. -/
theorem cite_ok : accepts { cites := [(4, 3)] } [5] F before := by decide +kernel
example : (alarms { into := [(4, 3)] } [5] F before).differ := by decide +kernel
/-- The gap of 31 Dec 2026: `5` stays and its proof names `3`, which is deleted. -/
example : (alarms { drop := [3] } [5] F before).deleted := by decide +kernel
/-- Delete, then merge; merge, then delete. -/
example : WF (Plan.sorted { into := [(4, 3), (2, 1)] } (Plan.sorted { drop := [7] } before).2).2 :=
  plans_ok (p := { drop := [7] }) (q := { into := [(4, 3), (2, 1)] }) (frozen := [5]) (fr' := [5]) (F := F) (F' := F) before_wf (by decide +kernel) (by decide +kernel)
example : WF (Plan.sorted { drop := [7] } (Plan.sorted { into := [(4, 3), (2, 1)] } before).2).2 :=
  plans_ok (p := { into := [(4, 3), (2, 1)] }) (q := { drop := [7] }) (frozen := [5]) (fr' := [5]) (F := F) (F' := F) before_wf (by decide +kernel) (by decide +kernel)
/-- Files in a circle: `3` in file 1 would cite `5` in file 2, which imports file 1. -/
example : (alarms { cites := [(4, 5)] } [] F before).files := by decide +kernel
end Examples
end Plans
