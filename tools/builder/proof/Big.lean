/- The whole big run: stopped at any moment and started again, texts that change in between, notes of what Lean asked for, order of work.
Core Lean only, on top of `Once.lean` (one pass of `build.py`). What each theorem leaves out stands with it. -/
import Once
namespace Big
open Once
variable (face : Nat → Nat)

/-! ## (a) Stopped at any moment. The writes of all files, mixed in any way, broken off anywhere, any number of starts -/

def file : Write → Nat | .off f => f | .made f _ => f | .on f _ => f
def own (f : Nat) (ws : List Write) : List Write := ws.filter (file · == f)

/-- The writes of ONE file, over all runs: `off` begins a compile (also after one that was broken off); then the file may be written, in halves too; a note only for
what was written last. Every beginning of an allowed list is allowed, so "broken off here" needs no case of its own. -/
def proto : Bool → Option Key → List Write → Bool
  | _, _, [] => true
  | _, _, .off _ :: r => proto true none r
  | true, _, .made _ k :: r => proto true (some k) r
  | true, some j, .on _ k :: r => k = j && proto false none r
  | _, _, _ => false

/-- The files whose note is false. -/
def At (d : Disk) (f : Nat) : Prop := ∀ k, d.note f = some k → d.made f = some k

theorem go_other (d : Disk) (w : Write) (f : Nat) (h : file w ≠ f) : (w.go d).note f = d.note f ∧ (w.go d).made f = d.made f := by
  cases w <;> simp [file] at h <;> simp [Write.go, put, Ne.symm h]

theorem go_own (f : Nat) (ws : List Write) : ∀ d e : Disk, d.note f = e.note f → d.made f = e.made f →
    (ws.foldl Write.go d).note f = ((own f ws).foldl Write.go e).note f ∧ (ws.foldl Write.go d).made f = ((own f ws).foldl Write.go e).made f := by
  induction ws with
  | nil => intro d e a b; exact ⟨a, b⟩
  | cons w r ih =>
    intro d e a b
    by_cases h : file w = f
    · have : own f (w :: r) = w :: own f r := by simp [own, h]
      rw [this]; refine ih _ _ ?_ ?_ <;> cases w <;> simp_all [Write.go, put, file]
    · have : own f (w :: r) = own f r := by simp [own, h]
      rw [this]; obtain ⟨x, y⟩ := go_other d w f h
      exact ih _ _ (x.trans a) (y.trans b)

theorem proto_at (f : Nat) (ws : List Write) : ∀ (o : Bool) (j : Option Key) (d : Disk), (∀ w ∈ ws, file w = f) → proto o j ws = true → At d f →
    (o = true → d.note f = none ∧ (j ≠ none → d.made f = j)) → At (ws.foldl Write.go d) f := by
  induction ws with
  | nil => intro o j d _ _ h _; exact h
  | cons w r ih =>
    intro o j d m p h c
    have m' : ∀ w ∈ r, file w = f := fun w e => m w (by simp [e])
    have e := m w (by simp)
    cases w with
    | off g =>
      simp only [file] at e; subst e
      refine ih true none _ m' (by cases o <;> simpa [proto] using p) ?_ (fun _ => ⟨by simp [Write.go], by simp⟩)
      intro k q; simp [Write.go] at q
    | made g k =>
      simp only [file] at e; subst e
      cases o with
      | false => simp [proto] at p
      | true =>
        have n := (c rfl).1
        refine ih true (some k) _ m' (by simpa [proto] using p) ?_ (fun _ => ⟨by simpa [Write.go] using n, by simp [Write.go]⟩)
        intro q x; simp [Write.go, n] at x
    | on g k =>
      simp only [file] at e; subst e
      cases o with
      | false => simp [proto] at p
      | true =>
        cases j with
        | none => simp [proto] at p
        | some j =>
          simp only [proto, Bool.and_eq_true, decide_eq_true_eq] at p
          obtain ⟨rfl, p⟩ := p
          have n := (c rfl).2 (by simp)
          refine ih false none _ m' p ?_ (by simp)
          intro q x; simp [Write.go] at x ⊢; rw [n, x]

/-- **None counted that is not good.** Wherever the run is broken off, however many files were open, however often it was started: every note is true. -/
theorem stop_true {d : Disk} (h : d.True) (ws : List Write) (p : ∀ f, proto false none (own f ws) = true) : (ws.foldl Write.go d).True := by
  intro f k e
  obtain ⟨a, b⟩ := go_own f ws d d rfl rfl
  rw [a] at e; rw [b]
  exact proto_at f (own f ws) false none d (by simp [own]) (p f) (h f) (by simp) k e

/-- **No good result lost**: a file the run did not begin keeps its note, and one whose last write was a note has it. So a stop loses only the files open then. -/
theorem stop_keeps (d : Disk) (ws : List Write) (f : Nat) :
    (own f ws = [] → (ws.foldl Write.go d).note f = d.note f) ∧ (∀ r k, own f ws = r ++ [.on f k] → (ws.foldl Write.go d).note f = some k) := by
  have a := (go_own f ws d d rfl rfl).1
  refine ⟨fun e => by rw [a, e]; rfl, fun r k e => ?_⟩
  rw [a, e, List.foldl_append]; simp [Write.go]

/-- **Why one builder at a time**: a `lean` that outlives its builder and writes after the next one has noted the file makes the note false. -/
theorem survivor_breaks : ¬ (([.off 0, .off 0, .made 0 (.mk 2 []), .on 0 (.mk 2 []), .made 0 (.mk 1 [])] : List Write).foldl Write.go empty.d).True := by
  intro h; have := h 0 (.mk 2 []) rfl; revert this; decide

/-! ## "Finished" has one definition, and the number said before a start is the number of compiles -/

/-- Finished: the note is the key of the PRESENT text. Not: "there is a note". A lost part (file, `.ilean`, notes asked for) counts as a lost note: `Once.lose`. -/
def finished (s : Src) (d : Disk) (f : Nat) : Bool := decide (d.note f = some (key face s f))
def todo (s : Src) (d : Disk) (f : Nat) : Bool := !finished face s d f && !decide (key face s f ∈ d.store)
/-- No two files have the same key. gln: 22 have a twin by text, none with a declaration. -/
def NoTwins (s : Src) (ord : List Nat) : Prop := ∀ f ∈ ord, ∀ g ∈ ord, key face s f = key face s g → f = g

theorem step_ok {s : Src} {seen n f} (old : Bool) (fails : Key → Bool) (h : Fine face s seen n) (hi : ∀ i ∈ s.imp f, i ∈ seen) (ok : ∀ i ∈ s.imp f, n.st i = .ok)
    (w : fails (key face s f) = false) : let n' := step face (inPass old) fails s n f
    n'.st f = .ok ∧ n'.d.note f = some (key face s f) ∧ (∀ x, x ≠ f → n'.d.note x = n.d.note x) ∧
    (if todo face s n.d f then n'.log = (f, key face s f, .ok) :: n.log ∧ n'.d.store = key face s f :: n.d.store else n'.log = n.log ∧ n'.d.store = n.d.store) := by
  have e := next_plain (x := facts face (inPass old) s n f) rfl rfl rfl rfl (by
    intro o m; obtain ⟨i, m', rfl⟩ := List.mem_map.1 m; exact h.plain i (hi i m'))
  have g : (facts face (inPass old) s n f).below.any (· != .ok) = false := by simpa [facts, List.any_map, Function.comp_def] using ok
  have b : (s.imp f).any (fun i => n.st i != .ok) = false := by simpa using ok
  have r := reads_key face h.notes fun i m => h.done i (hi i m) (ok i m)
  rw [g] at e; simp only [Bool.false_eq_true, ite_false] at e
  have fi : (facts face (inPass old) s n f).fits = finished face s n.d f := rfl
  have fs : (facts face (inPass old) s n f).stored = decide (key face s f ∈ n.d.store) := rfl
  rw [fi, fs] at e
  show _ ∧ _; unfold step; simp only [show (inPass old).cure = true from rfl, e, todo]
  cases a : finished face s n.d f with
  | true => exact ⟨put_self .., (by simpa [finished] using a : n.d.note f = some (key face s f)), fun _ _ => rfl, by simp [act]⟩
  | false =>
    cases c : decide (key face s f ∈ n.d.store) with
    | true => exact ⟨put_self .., put_self .., fun _ hx => put_other _ _ hx, by simp [act]⟩
    | false => simp only [act, r, b, w, Bool.false_eq_true, ite_false]; exact ⟨put_self .., put_self .., fun _ hx => put_other _ _ hx, by simp⟩

/-- What a pass without failures does, exactly: it compiles the files `todo` lists at its start, once each, and all are finished after it. -/
theorem pass_exact {s : Src} (old : Bool) (fails : Key → Bool) (ord : List Nat) : ∀ {seen n}, Order s seen ord → Fine face s seen n → (∀ f ∈ seen, n.st f = .ok) →
    (∀ f ∈ ord, fails (key face s f) = false) → NoTwins face s ord → let n' := pass face (inPass old) fails s ord n
    n'.log.map (·.1) = (ord.filter (todo face s n.d)).reverse ++ n.log.map (·.1) ∧ (∀ f ∈ ord, n'.d.note f = some (key face s f)) ∧ (∀ f, f ∉ ord → n'.d.note f = n.d.note f) ∧
    (∀ k, k ∈ n'.d.store → k ∈ n.d.store ∨ ∃ f ∈ ord, k = key face s f) := by
  induction ord with
  | nil => intro seen n _ _ _ _ _; exact ⟨by simp [pass], by simp, by simp [pass], fun k m => .inl m⟩
  | cons f r ih =>
    intro seen n o h a w t
    obtain ⟨s1, s2, s3, s4⟩ := step_ok face old fails h o.2.1 (fun i m => a i (o.2.1 i m)) (w f (by simp))
    have h' := did_fine face h (step_did face old fails h o.2.1)
    have nin : f ∉ r := by
      have : ∀ (r : List Nat) (seen : List Nat), f ∈ seen → Order s seen r → f ∉ r := by
        intro r; induction r with
        | nil => simp
        | cons g r ih => intro seen m o e; cases e with
          | head => exact o.1 m
          | tail _ e => exact ih (g :: seen) (by simp [m]) o.2.2 e
      exact this r _ (by simp) o.2.2
    have others : ∀ x, x ≠ f → (step face (inPass old) fails s n f).st x = n.st x := fun x hx => ((step_did face old fails h o.2.1).other x hx).2.2
    obtain ⟨i1, i2, i3, i4⟩ := ih o.2.2 h' (fun x m => by by_cases hx : x = f; · subst hx; exact s1
                                                          · rw [others x hx]; exact a x (by simpa [hx] using m))
      (fun x m => w x (by simp [m])) (fun x m y m' => t x (by simp [m]) y (by simp [m']))
    have same : r.filter (todo face s (step face (inPass old) fails s n f).d) = r.filter (todo face s n.d) := by
      apply List.filter_congr; intro x m
      have hx : x ≠ f := fun e => nin (e ▸ m)
      have hk : key face s x ≠ key face s f := fun e => hx (t x (by simp [m]) f (by simp) e)
      unfold todo finished; rw [s3 x hx]
      by_cases c : todo face s n.d f = true
      · rw [ite_eq_left c] at s4; rw [s4.2]; simp [hk]
      · rw [ite_eq_right c] at s4; rw [s4.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show List.map _ (pass face (inPass old) fails s r _).log = _
      rw [i1, same]
      by_cases c : todo face s n.d f = true
      · rw [ite_eq_left c] at s4; rw [s4.1]; simp [c]
      · rw [ite_eq_right c] at s4; rw [s4.1]; simp [c]
    · intro x m; by_cases hx : x = f
      · subst hx; exact (i3 x nin).trans s2
      · exact i2 x (by simpa [hx] using m)
    · intro x m; simp only [List.mem_cons, not_or] at m; exact (i3 x m.2).trans (s3 x m.1)
    · intro k m; rcases i4 k m with q | ⟨g, q, e⟩
      · by_cases c : todo face s n.d f = true
        · rw [ite_eq_left c] at s4; rw [s4.2] at q; simp at q
          rcases q with q | q
          · exact .inr ⟨f, by simp, q⟩
          · exact .inl q
        · rw [ite_eq_right c] at s4; rw [s4.2] at q; exact .inl q
      · exact .inr ⟨g, by simp [q], e⟩

def cost (w : Nat → Nat) (l : List Nat) : Nat := (l.map w).sum
/-- What the compiles of a run cost: `w` is the time of each file (constant 1: their number). -/
def spent (w : Nat → Nat) (n : Now) : Nat := cost w (n.log.map (·.1))

theorem sum_app (w : Nat → Nat) (a b : List Nat) : cost w (a ++ b) = cost w a + cost w b := by simp [cost]
theorem sum_perm (w : Nat → Nat) {a b : List Nat} (h : a.Perm b) : cost w a = cost w b := by
  induction h with | nil => rfl | cons x _ ih => simp [cost] at *; exact ih | swap x y l => simp [cost]; omega | trans _ _ a b => exact a.trans b
theorem sum_rev (w : Nat → Nat) (a : List Nat) : cost w a.reverse = cost w a := sum_perm w (List.reverse_perm a)
theorem sum_split (w : Nat → Nat) (p : Nat → Bool) (l : List Nat) : cost w (l.filter p) + cost w (l.filter fun f => !p f) = cost w l := by
  induction l with | nil => rfl | cons a l ih => cases h : p a <;> simp [cost, h] at * <;> omega

/-- A start: true notes, no outcome yet, the text, an order with imports first, nothing fails, no twins. -/
structure Start (s : Src) (ord : List Nat) (fails : Key → Bool) (n : Now) : Prop where
  order : Order s [] ord
  notes : n.d.True
  green : ∀ f ∈ ord, fails (key face s f) = false
  twins : NoTwins face s ord

/-- **The number said before the start is the number of compiles** (and their cost). So a count of anything else, like "a note is there", shows up as a difference. -/
theorem forecast {s ord fails n} (old : Bool) (h : Start face s ord fails n) (w : Nat → Nat) :
    spent w (pass face (inPass old) fails s ord n) = spent w n + cost w (ord.filter (todo face s n.d)) := by
  have := (pass_exact face old fails ord h.order ⟨h.notes, by simp, by simp⟩ (by simp) h.green h.twins).1
  unfold spent; rw [this, sum_app, sum_rev]; omega

/-- **(d) The order does not matter for the sum.** -/
theorem order_free {s ord ord' fails n} (old old' : Bool) (h : Start face s ord fails n) (h' : Start face s ord' fails n) (p : ord.Perm ord') (w : Nat → Nat) :
    spent w (pass face (inPass old) fails s ord n) = spent w (pass face (inPass old') fails s ord' n) := by
  rw [forecast face old h, forecast face old' h', sum_perm w (p.filter _)]

/-! ## (b) The text changes after some files are done -/

/-- The import lines are part of what a file shows. -/
def Heads (a b : Src) : Prop := ∀ f, face (a.text f) = face (b.text f) → a.imp f = b.imp f

theorem map_same {l : List Nat} {g h : Nat → Key} (e : l.map g = l.map h) : ∀ i ∈ l, g i = h i := by
  intro i m; induction l with
  | nil => simp at m
  | cons a l ih => simp at e; simp at m; rcases m with rfl | m; exact e.1; exact e.2 i m

theorem shown_differs {a b : Src} (hd : Heads face a b) {f} (h : Shown face a b f) : shows face a f ≠ shows face b f := by
  induction h with
  | face h => intro e; rw [shows_eq, shows_eq] at e; injection e; contradiction
  | imp h => intro e; rw [shows_eq, shows_eq] at e; injection e with e _; exact h (hd _ e)
  | above m _ ih => intro e; rw [shows_eq, shows_eq] at e; injection e with e q; rw [hd _ e] at q; exact ih (map_same q _ m)

/-- **Exactly these finished files stay finished**: those not edited, and above no file that shows something else. `Once.untouched` was one half. -/
theorem stays_iff {a b : Src} (hd : Heads face a b) (f : Nat) : key face a f = key face b f ↔ ¬ Touched face a b f := by
  refine ⟨fun e t => ?_, untouched face a b f⟩
  unfold key at e; injection e with e q
  rcases t with t | t | ⟨i, m, t⟩
  · exact t e
  · exact t (hd f (by rw [e]))
  · rw [hd f (by rw [e])] at q; exact shown_differs face hd t (map_same q i m)

/-- No key of one text is the key of another file in the other text. -/
def Apart (a b : Src) : Prop := ∀ f g, key face a f = key face b g → f = g

/-- **(d) "Wait" or "go", as a number.** A run on text `a` has done the files `first`; then the text becomes `b` and all is compiled. Compared with waiting for `b`, exactly
the files of `first` whose key changes (`stays_iff`: those the change touches) are paid twice. Weights: the times; empty folder at the start. -/
theorem wait_or_go {a b : Src} {first all fails fails'} (old old' : Bool) (n : Now) (e : n = empty) (h : Start face a first fails n) (ap : Apart face a b)
    (o : Order b [] all) (g : ∀ f ∈ all, fails' (key face b f) = false) (t : NoTwins face b all) (sub : ∀ f ∈ first, f ∈ all) (nd : all.Nodup) (ndf : first.Nodup) (w : Nat → Nat) :
    spent w (pass face (inPass old') fails' b all (pass face (inPass old) fails a first n)) =
      cost w all + cost w (first.filter fun f => decide (key face a f ≠ key face b f)) := by
  obtain ⟨p1, p2, p3, p4⟩ := pass_exact face old fails first h.order ⟨h.notes, by simp, by simp⟩ (by simp) h.green h.twins
  have tr := (right face old fails h.order h.notes).1
  rw [forecast face old' ⟨o, tr, g, t⟩]
  have none_done : ∀ s f, todo face s n.d f = true := by intro s f; subst e; simp [todo, finished, empty]
  have s1 : spent w (pass face (inPass old) fails a first n) = cost w first := by
    unfold spent; rw [p1, List.filter_eq_self.2 (fun f _ => none_done a f), sum_app, sum_rev]; subst e; simp [cost, empty]
  have s2 : all.filter (todo face b (pass face (inPass old) fails a first n).d) = all.filter (fun f => !(decide (f ∈ first) && decide (key face a f = key face b f))) := by
    apply List.filter_congr; intro f _
    have st : key face b f ∈ (pass face (inPass old) fails a first n).d.store → f ∈ first ∧ key face a f = key face b f := by
      intro m; rcases p4 _ m with m | ⟨x, m', q⟩
      · subst e; simp [empty] at m
      · have := ap x f q.symm; subst this; exact ⟨m', q.symm⟩
    by_cases m : f ∈ first
    · by_cases k : key face a f = key face b f
      · simp [todo, finished, p2 f m, k, m]
      · have : key face b f ∉ (pass face (inPass old) fails a first n).d.store := fun x => k (st x).2
        simp [todo, finished, p2 f m, k, this]
    · have q : key face b f ∉ (pass face (inPass old) fails a first n).d.store := fun x => m (st x).1
      have : (pass face (inPass old) fails a first n).d.note f = none := by rw [p3 f m]; subst e; rfl
      simp [todo, finished, this, q, m]
  rw [s1, s2]
  have s3 := sum_split w (fun f => decide (f ∈ first) && decide (key face a f = key face b f)) all
  have s4 := sum_split w (fun f => decide (key face a f = key face b f)) first
  have s5 : (all.filter fun f => decide (f ∈ first) && decide (key face a f = key face b f)).Perm (first.filter fun f => decide (key face a f = key face b f)) := by
    rw [List.perm_iff_count]; intro x
    rw [(nd.sublist List.filter_sublist).count, (ndf.sublist List.filter_sublist).count]
    by_cases m : x ∈ first <;> simp [m, sub]
  rw [sum_perm w s5] at s3
  have s6 : (first.filter fun f => !decide (key face a f = key face b f)) = first.filter fun f => decide (key face a f ≠ key face b f) := by apply List.filter_congr; intro f _; simp
  rw [s6] at s4; omega

/-- So: while only files outside the coming change are compiled, going on costs nothing. -/
theorem go_free {a b : Src} {first : List Nat} (h : ∀ f ∈ first, ¬ Touched face a b f) (w : Nat → Nat) : cost w (first.filter fun f => decide (key face a f ≠ key face b f)) = 0 := by
  rw [List.filter_eq_nil_iff.2]; rfl; intro f m; simp [untouched face a b f (h f m)]

/-! ## (c) Notes of what Lean asked for -/

/-- ASSUMED ABOUT LEAN, nowhere proved: its work on one declaration is such a program. It sees the imported files only through questions "what is NAME?", its next
step depends on nothing but the answers, and every answered question is in the notes. A walk through a whole table (simp set, instances, namespaces, order) is a hidden question. -/
inductive Work (V : Type)
  | done (v : V)
  | ask (name : Nat) (next : Option V → Work V)
abbrev Env (V : Type) := Nat → Option V

def Work.run {V} (e : Env V) : Work V → V
  | .done v => v
  | .ask n k => (k (e n)).run e
/-- The notes: names that were there. Failed questions are not needed for deletions (the recorder does not write them); for new names they are. -/
def Work.notes {V} (e : Env V) : Work V → List Nat
  | .done _ => []
  | .ask n k => (if (e n).isSome then [n] else []) ++ (k (e n)).notes e

def without {V} (gone : Nat → Bool) (e : Env V) : Env V := fun n => if gone n then none else e n

theorem same {V} (gone : Nat → Bool) (e : Env V) (p : Work V) (h : ∀ n ∈ p.notes e, gone n = false) :
    p.run (without gone e) = p.run e ∧ p.notes (without gone e) = p.notes e := by
  induction p with
  | done v => exact ⟨rfl, rfl⟩
  | ask n k ih =>
    have : without gone e n = e n := by
      unfold without; cases c : e n with
      | none => simp
      | some v => rw [h n (by simp [Work.notes, c])]; simp
    simp only [Work.run, Work.notes, this]
    obtain ⟨a, b⟩ := ih (e n) (fun m q => h m (by simp [Work.notes, q]))
    exact ⟨a, by rw [b]⟩

/-- All declarations of all files, imports first: name and work. Its result can be asked for by those after it. -/
abbrev Text (V : Type) := List (Nat × Work V)
def make {V} : Env V → Text V → Env V
  | e, [] => e
  | e, (n, p) :: r => make (put e n (some (p.run e))) r
/-- What was noted for each declaration. -/
def noted {V} : Env V → Text V → List (Nat × List Nat)
  | _, [] => []
  | e, (n, p) :: r => (n, p.notes e) :: noted (put e n (some (p.run e))) r
def cut {V} (gone : Nat → Bool) (t : Text V) : Text V := t.filter fun x => !gone x.1

theorem without_put {V} (gone : Nat → Bool) (e : Env V) (n v) : without gone (put e n (some v)) = if gone n then without gone e else put (without gone e) n (some v) := by
  funext x; unfold without put; by_cases c : x = n
  · subst c; cases h : gone x <;> simp [h]
  · cases h : gone n <;> simp [c]

/-- **(c) A deletion that no kept declaration's notes name changes nothing else**: compiling the shorter text gives the old results without the deleted ones, and the same notes.
So a file whose notes name nothing deleted need not be compiled, and a file that only lost declarations can be cut in its `.olean`; and its old notes serve for the next deletion. -/
theorem cut_ok {V} (gone : Nat → Bool) (t : Text V) : ∀ e : Env V, (∀ x ∈ noted e t, gone x.1 = false → ∀ n ∈ x.2, gone n = false) →
    make (without gone e) (cut gone t) = without gone (make e t) ∧ noted (without gone e) (cut gone t) = (noted e t).filter fun x => !gone x.1 := by
  induction t with
  | nil => intro e _; exact ⟨rfl, rfl⟩
  | cons x r ih =>
    intro e h; obtain ⟨n, p⟩ := x
    have i := ih (put e n (some (p.run e))) (fun x m => h x (by simp [noted, m]))
    rw [without_put] at i
    cases g : gone n with
    | true => simpa [cut, make, noted, g] using i
    | false =>
      obtain ⟨a, b⟩ := same gone e p (h (n, p.notes e) (by simp [noted]) g)
      simp only [g, Bool.false_eq_true, ite_false] at i
      simpa [cut, make, noted, g, a, b] using i

/-- Two deletions one after the other: the notes of the first compile serve for both, no compile in between. -/
theorem cut_twice {V} (g h : Nat → Bool) (t : Text V) (e : Env V) (a : ∀ x ∈ noted e t, g x.1 = false → ∀ n ∈ x.2, g n = false)
    (b : ∀ x ∈ noted e t, h x.1 = false → ∀ n ∈ x.2, h n = false) :
    make (without h (without g e)) (cut h (cut g t)) = without h (without g (make e t)) := by
  obtain ⟨p, q⟩ := cut_ok g t e a
  rw [← p]; refine (cut_ok h (cut g t) (without g e) fun x m => ?_).1
  rw [q] at m; exact b x (List.mem_filter.1 m).1

/-- Without the condition it is false: 1 asks for 0, 0 is deleted. -/
theorem cut_needs : ∃ (t : Text Nat) (gone : Nat → Bool), make (fun _ => none) (cut gone t) ≠ without gone (make (fun _ => none) t) :=
  ⟨[(0, .done 5), (1, .ask 0 fun a => .done (a.getD 0))], (· == 0), fun h => absurd (congrFun h 1) (by decide)⟩
end Big
