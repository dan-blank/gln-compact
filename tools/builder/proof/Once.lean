/- A run of the builder (`build.py`, driven by `auto`): files, edits, put-backs, passes, the notes it keeps, and what it compiles.
Core Lean only. `next` is the rule; `build.py` has the same function `next_`.
Not in the model: hashes that collide, a compiler that answers differently for the same input, `OWED`, limits of memory and time. -/
namespace Once

/-! ## 1. Notes in general: a note is kept under all it depends on, or it can be wrong -/

/-- A note book for a computation `f`: rows of input and answer. -/
abbrev Book (K V : Type) := List (K × V)
def Book.look {K V} [DecidableEq K] (b : Book K V) (k : K) : Option V := (b.find? (·.1 = k)).map (·.2)
def Book.True {K V} (f : K → V) (b : Book K V) : Prop := ∀ r ∈ b, r.2 = f r.1

/-- Ask the book first; compute and note only what is not in it. The number counts the computations. -/
def ask {K V} [DecidableEq K] (f : K → V) : List K → Book K V → Nat → Book K V × Nat
  | [], b, n => (b, n)
  | k :: ks, b, n => match b.look k with
    | some _ => ask f ks b n
    | none => ask f ks ((k, f k) :: b) (n + 1)

/-- **A note under everything it depends on cannot be stale**, whatever happened since. -/
theorem look_true {K V} [DecidableEq K] {f : K → V} {b : Book K V} (h : b.True f) {k v} (e : b.look k = some v) : v = f k := by
  unfold Book.look at e
  cases g : b.find? (·.1 = k) with
  | none => simp [g] at e
  | some r =>
    have := h r (List.mem_of_find?_eq_some g); have q := List.find?_some g
    simp [g] at e q; subst e; subst q; exact this

theorem ask_true {K V} [DecidableEq K] {f : K → V} (ks : List K) : ∀ (b : Book K V) n, b.True f → (ask f ks b n).1.True f := by
  induction ks with
  | nil => intro b n h; exact h
  | cons k ks ih =>
    intro b n h; unfold ask; split
    · exact ih _ _ h
    · refine ih _ _ fun r hr => ?_
      cases hr with
      | head => rfl
      | tail _ hr => exact h r hr

/-- **A note that leaves out something it depends on goes wrong**: if the answer differs for two values of what was left out, a history gives the wrong one. -/
theorem left_out_is_wrong {X Y V} [DecidableEq X] (f : X → Y → V) (x : X) (y y' : Y) (h : f x y ≠ f x y') :
    ∃ b : Book X V, b = [(x, f x y)] ∧ b.look x = some (f x y) ∧ b.look x ≠ some (f x y') :=
  ⟨_, rfl, by simp [Book.look], by simpa [Book.look] using h⟩

/-! ## 2. The rule -/

inductive State | ok | old | error | needs | owed
deriving DecidableEq, Repr
/-- keep: what is there counts; take: from the store; leave: what is there stays, does not count; wait: something below is not in order; compile; skip: owed. -/
inductive Action | keep | take | leave | wait | compile | skip
deriving DecidableEq, Repr

/-- What the builder looks at before it does something with a file. -/
structure Facts where
  old : Bool          -- OLD
  stop : Bool         -- STOP
  owing : Bool        -- OWED
  only : Bool         -- OLD=try: only this one file is the question, what stands between may be old
  skip : Bool         -- `owed.py` lists it
  below : List State  -- the outcomes of its imports
  fits : Bool         -- `.key` is its key now, and its files are there
  same : Bool         -- `.own` is its text now, and its files are there
  lent : Bool         -- `.key` is its key now with the mark `owed`, and its files are there
  stored : Bool       -- the store has it

/-- The rule. `cure = false`: as it was until 31 Dec 2026, 11:24. -/
def next (cure : Bool) (x : Facts) : Action :=
  let bad := x.below.any (· != .ok)
  let red := x.below.any fun s => s == .error || s == .needs
  let soft := x.owing && !red && (x.below.all fun s => s == .ok || s == .old || s == .owed)
  if x.skip then .skip
  else if bad && !soft && (!x.old || x.stop && red) then .wait
  else if (soft || !bad) && x.fits then .keep
  else if x.old && (bad || x.only || !cure) && x.same || x.owing && x.lent then .leave
  else if !bad && x.stored then .take
  else .compile

/-! ## 3. Files, keys, the disk -/

/-- What a file was compiled from: its text, and what its imports showed. The program keeps a hash of it. -/
inductive Key | mk (text : Nat) (below : List Key)

mutual
def Key.dec : (a b : Key) → Decidable (a = b)
  | .mk t ks, .mk u ls => match Nat.decEq t u, decs ks ls with
    | isTrue h, isTrue g => isTrue (by rw [h, g])
    | isFalse h, _ => isFalse (by intro e; injection e; contradiction)
    | _, isFalse h => isFalse (by intro e; injection e; contradiction)
def decs : (a b : List Key) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | k :: ks, l :: ls => match Key.dec k l, decs ks ls with
    | isTrue h, isTrue g => isTrue (by rw [h, g])
    | isFalse h, _ => isFalse (by intro e; injection e; contradiction)
    | _, isFalse h => isFalse (by intro e; injection e; contradiction)
end
instance : DecidableEq Key := Key.dec

/-- The sources at one moment. `face`: of a text, what files above can see (without the proofs of theorems). -/
structure Src where
  text : Nat → Nat
  imp : Nat → List Nat
  rank : Nat → Nat
  low : ∀ f, ∀ i ∈ imp f, rank i < rank f

variable (face : Nat → Nat)

/-- What a file shows to those above, if everything is compiled from the sources as they are now (the number: how deep to look). -/
def look (s : Src) : Nat → Nat → Key
  | 0, _ => .mk 0 []
  | n + 1, f => .mk (face (s.text f)) ((s.imp f).map (look s n))
def shows (s : Src) (f : Nat) : Key := look face s (s.rank f + 1) f
def key (s : Src) (f : Nat) : Key := .mk (s.text f) ((s.imp f).map (shows face s))

theorem look_deep (s : Src) : ∀ n m f, s.rank f < n → s.rank f < m → look face s n f = look face s m f := by
  intro n; induction n with
  | zero => intro m f h; omega
  | succ n ih => intro m f h g; cases m with
    | zero => omega
    | succ m => simp only [look]; congr 1; apply List.map_congr_left; intro i hi; have := s.low f i hi; exact ih m i (by omega) (by omega)

theorem shows_eq (s : Src) (f : Nat) : shows face s f = .mk (face (s.text f)) ((s.imp f).map (shows face s)) := by
  show Key.mk _ _ = Key.mk _ _; congr 1; apply List.map_congr_left; intro i hi; have := s.low f i hi; exact look_deep face s _ _ i (by omega) (by omega)

/-- What a compiled file shows: the same without the proofs. -/
def Key.bare : Key → Key | .mk t ks => .mk (face t) ks
theorem face_key (s : Src) (f : Nat) : (key face s f).bare face = shows face s f := by rw [shows_eq]; rfl

structure Disk where
  made : Nat → Option Key   -- what the compiled file was really compiled from. No program can read this
  note : Nat → Option Key   -- `.key`
  own : Nat → Option Nat    -- `.own`
  store : List Key          -- what the store has

def put {α} (g : Nat → α) (f : Nat) (a : α) : Nat → α := fun x => if x = f then a else g x
@[simp] theorem put_self {α} (g : Nat → α) (f a) : put g f a f = a := by simp [put]
theorem put_other {α} (g : Nat → α) {f x} (a) (h : x ≠ f) : put g f a x = g x := by simp [put, h]

/-- **Every note is true**: it says what the compiled file beside it was compiled from. -/
def Disk.True (d : Disk) : Prop := ∀ f k, d.note f = some k → d.made f = some k

structure Now where
  d : Disk
  st : Nat → State
  log : List (Nat × Key × State)   -- what was compiled: file, its key, outcome

/-- From what `lean` really reads: the text, and what the compiled imports on the disk show. -/
def reads (s : Src) (d : Disk) (f : Nat) : Key :=
  .mk (s.text f) ((s.imp f).map fun i => ((d.made i).map (Key.bare face)).getD (.mk 0 []))

structure Mode where
  cure : Bool := true
  old : Bool := true
  stop : Bool := true
  only : Bool := false

def facts (m : Mode) (s : Src) (n : Now) (f : Nat) : Facts :=
  { old := m.old, stop := m.stop, owing := false, only := m.only, skip := false, below := (s.imp f).map n.st
    fits := decide (n.d.note f = some (key face s f)), same := decide (n.d.own f = some (s.text f)), lent := false
    stored := decide (key face s f ∈ n.d.store) }

/-- What an action does. `fails`: what does not compile. -/
def act (fails : Key → Bool) (s : Src) (n : Now) (f : Nat) (a : Action) : Now :=
  let k := key face s f
  match a with
  | .keep => { n with st := put n.st f .ok }
  | .leave => { n with st := put n.st f .old }
  | .wait => { n with st := put n.st f .needs }
  | .skip => { n with st := put n.st f .owed }
  | .take => { n with d := { n.d with made := put n.d.made f (some k), note := put n.d.note f (some k), own := put n.d.own f (some (s.text f)) }, st := put n.st f .ok }
  | .compile =>
    if fails (reads face s n.d f) then   -- the notes go first, what lies there stays
      { d := { n.d with note := put n.d.note f none, own := put n.d.own f none }, st := put n.st f .error, log := (f, k, .error) :: n.log }
    else if (s.imp f).any (fun i => n.st i != .ok) then
      { d := { n.d with made := put n.d.made f (some (reads face s n.d f)), note := put n.d.note f none, own := put n.d.own f (some (s.text f)) }
        st := put n.st f .old, log := (f, k, .old) :: n.log }
    else
      { d := { made := put n.d.made f (some (reads face s n.d f)), note := put n.d.note f (some k), own := put n.d.own f (some (s.text f)), store := k :: n.d.store }
        st := put n.st f .ok, log := (f, k, .ok) :: n.log }

/-- One file. -/
def step (m : Mode) (fails : Key → Bool) (s : Src) (n : Now) (f : Nat) : Now := act face fails s n f (next m.cure (facts face m s n f))

def pass (m : Mode) (fails : Key → Bool) (s : Src) (ord : List Nat) (n : Now) : Now := ord.foldl (step face m fails s) n

/-- Each file once, and after its imports. -/
def Order (s : Src) : List Nat → List Nat → Prop
  | _, [] => True
  | seen, f :: r => f ∉ seen ∧ (∀ i ∈ s.imp f, i ∈ seen) ∧ Order s (f :: seen) r

/-! ## 4. The cured rule in a pass (STOP, as `auto` always sets it; OLD or not) -/

def plain (o : State) : Prop := o = .ok ∨ o = .error ∨ o = .needs

theorem next_plain {x : Facts} (hs : x.stop = true) (hw : x.owing = false) (ho : x.only = false) (hk : x.skip = false) (h : ∀ o ∈ x.below, plain o) :
    next true x = if x.below.any (· != .ok) then .wait else if x.fits then .keep else if x.stored then .take else .compile := by
  have red : (x.below.any fun s => s == .error || s == .needs) = x.below.any (· != .ok) := by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
    constructor
    · rintro ⟨o, m, e⟩; refine ⟨o, m, ?_⟩; revert e; cases o <;> decide
    · rintro ⟨o, m, e⟩; refine ⟨o, m, ?_⟩; revert e; rcases h o m with r | r | r <;> subst r <;> decide
  unfold next; simp only [red, hs, hw, ho, hk]
  cases x.below.any (· != .ok) <;> cases x.old <;> cases x.fits <;> cases x.stored <;> simp

/-- Good so far: the notes are true, and what is done is in order. -/
structure Fine (s : Src) (seen : List Nat) (n : Now) : Prop where
  notes : n.d.True
  plain : ∀ f ∈ seen, plain (n.st f)
  done : ∀ f ∈ seen, n.st f = .ok → n.d.note f = some (key face s f)

/-- What one step does. -/
structure Did (fails : Key → Bool) (s : Src) (f : Nat) (n n' : Now) : Prop where
  other : ∀ x, x ≠ f → n'.d.note x = n.d.note x ∧ n'.d.made x = n.d.made x ∧ n'.st x = n.st x
  self : (n'.st f = .ok ∧ n'.d.note f = some (key face s f) ∧ n'.d.made f = some (key face s f) ∧ n'.log = n.log)
    ∨ (n'.st f = .needs ∧ n'.d = n.d ∧ n'.log = n.log ∧ ∃ i ∈ s.imp f, n.st i ≠ .ok)
    ∨ (n.d.note f ≠ some (key face s f) ∧ n'.st f = .ok ∧ n'.d.note f = some (key face s f) ∧ n'.d.made f = some (key face s f) ∧ n'.log = (f, key face s f, .ok) :: n.log)
    ∨ (n.d.note f ≠ some (key face s f) ∧ n'.st f = .error ∧ n'.d.note f = none ∧ n'.log = (f, key face s f, .error) :: n.log ∧ fails (key face s f) = true)

/-- If the imports are in order, `lean` reads what the key says. -/
theorem reads_key {s : Src} {n : Now} {f : Nat} (h : n.d.True) (hi : ∀ i ∈ s.imp f, n.d.note i = some (key face s i)) : reads face s n.d f = key face s f := by
  unfold reads key; congr 1
  apply List.map_congr_left; intro i m
  simp [h i _ (hi i m), face_key]

def inPass (old : Bool) : Mode := { cure := true, old := old, stop := true, only := false }

theorem step_did {s : Src} {seen n f} (old : Bool) (fails : Key → Bool) (h : Fine face s seen n) (hi : ∀ i ∈ s.imp f, i ∈ seen) :
    Did face fails s f n (step face (inPass old) fails s n f) := by
  have e := next_plain (x := facts face (inPass old) s n f) rfl rfl rfl rfl (by
    intro o m; obtain ⟨i, m', rfl⟩ := List.mem_map.1 m; exact h.plain i (hi i m'))
  have g : (facts face (inPass old) s n f).below.any (· != .ok) = (s.imp f).any (fun i => n.st i != .ok) := by simp [facts, List.any_map, Function.comp_def]
  rw [g] at e; unfold step; change Did face fails s f n (act face fails s n f (next true (facts face (inPass old) s n f)))
  rw [e]; clear e g
  cases b : (s.imp f).any (fun i => n.st i != .ok) with
  | true => rw [ite_eq_left rfl]; exact ⟨fun x hx => ⟨rfl, rfl, put_other _ _ hx⟩, .inr (.inl ⟨put_self .., rfl, rfl, by simpa using b⟩)⟩
  | false =>
    have ok : ∀ i ∈ s.imp f, n.st i = .ok := by simpa using b
    rw [ite_eq_right (by simp)]
    have r := reads_key face h.notes fun i m => h.done i (hi i m) (ok i m)
    by_cases c : n.d.note f = some (key face s f)
    · have : (facts face (inPass old) s n f).fits = true := by simp [facts, c]
      rw [ite_eq_left this]
      exact ⟨fun x hx => ⟨rfl, rfl, put_other _ _ hx⟩, .inl ⟨put_self .., c, h.notes _ _ c, rfl⟩⟩
    · have : (facts face (inPass old) s n f).fits = false := by simp [facts, c]
      rw [ite_eq_right (by simp [this])]
      cases w : (facts face (inPass old) s n f).stored with
      | true => rw [ite_eq_left rfl]; exact ⟨fun x hx => ⟨put_other _ _ hx, put_other _ _ hx, put_other _ _ hx⟩, .inl ⟨put_self .., put_self .., put_self .., rfl⟩⟩
      | false =>
        rw [ite_eq_right (by simp)]; simp only [act, r, b, Bool.false_eq_true, ite_false]
        cases w : fails (key face s f) with
        | true => exact ⟨fun x hx => ⟨put_other _ _ hx, rfl, put_other _ _ hx⟩, .inr (.inr (.inr ⟨c, put_self .., put_self .., rfl, w⟩))⟩
        | false => exact ⟨fun x hx => ⟨put_other _ _ hx, put_other _ _ hx, put_other _ _ hx⟩, .inr (.inr (.inl ⟨c, put_self .., put_self .., put_self .., rfl⟩))⟩

theorem did_fine {fails : Key → Bool} {s : Src} {seen n n' f} (h : Fine face s seen n) (d : Did face fails s f n n') : Fine face s (f :: seen) n' := by
  have old : ∀ x, x ≠ f → ∀ k, n'.d.note x = some k → n'.d.made x = some k := fun x hx k e => by
    obtain ⟨a, b, _⟩ := d.other x hx; rw [a] at e; rw [b]; exact h.notes x k e
  refine ⟨fun x k e => ?_, fun x m => ?_, fun x m e => ?_⟩
  · by_cases hx : x = f
    · subst hx
      rcases d.self with ⟨_, a, b, _⟩ | ⟨_, a, _⟩ | ⟨_, _, a, b, _⟩ | ⟨_, _, a, _⟩
      · rw [b, ← a, e]
      · rw [a] at e ⊢; exact h.notes x k e
      · rw [b, ← a, e]
      · rw [a] at e; cases e
    · exact old x hx k e
  · by_cases hx : x = f
    · subst hx; rcases d.self with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨_, a, _⟩ <;> simp [plain, a]
    · rw [(d.other x hx).2.2]; exact h.plain x (by simpa [hx] using m)
  · by_cases hx : x = f
    · subst hx; rcases d.self with ⟨_, a, _⟩ | ⟨a, _⟩ | ⟨_, _, a, _⟩ | ⟨_, a, _⟩
      · exact a
      · rw [a] at e; cases e
      · exact a
      · rw [a] at e; cases e
    · obtain ⟨a, _, c⟩ := d.other x hx; rw [a]; rw [c] at e; exact h.done x (by simpa [hx] using m) e

theorem pass_fine {s : Src} (old : Bool) (fails : Key → Bool) (ord : List Nat) : ∀ {seen n}, Order s seen ord → Fine face s seen n →
    Fine face s (ord.reverse ++ seen) (pass face (inPass old) fails s ord n) := by
  induction ord with
  | nil => intro seen n _ h; exact h
  | cons f r ih =>
    intro seen n o h
    have := ih o.2.2 (did_fine face h (step_did face old fails h o.2.1))
    simpa [pass] using this

/-- **Right.** What a pass calls `ok` was compiled from its present text and from what its imports show now. Nothing is called `old`. And all notes stay true.
This is correctness in the sense of A. Mokhov, N. Mitchell, S. Peyton Jones, Build systems à la carte: Theory and practice, JFP 30, e11, 2020, section 3.6, https://doi.org/10.1017/S0956796820000088, for the rule of build.py. -/
theorem right {s : Src} (old : Bool) (fails : Key → Bool) {ord n} (o : Order s [] ord) (h : n.d.True) :
    let n' := pass face (inPass old) fails s ord n
    n'.d.True ∧ ∀ f ∈ ord, (n'.st f = .ok → n'.d.made f = some (key face s f)) ∧ n'.st f ≠ .old := by
  have g := pass_fine face old fails ord o (n := n) ⟨h, by simp, by simp⟩
  refine ⟨g.notes, fun f m => ⟨fun e => g.notes _ _ (g.done f (by simp [m]) e), fun e => ?_⟩⟩
  have := g.plain f (by simp [m]); simp [plain, e] at this

/-! ## 5. No needless compile -/

/-- Successful compiles of a file. -/
def good (f : Nat) (l : List (Nat × Key × State)) : Nat := l.countP fun r => r.1 == f && r.2.2 != .error

/-- A pass that begins: what lies there now (after edits, put-backs, repairs), what fails, and which notes a restart of the machine took. -/
structure Round where
  s : Src
  ord : List Nat
  fails : Key → Bool
  old : Bool
  lost : Nat → Bool

def lose (g : Nat → Bool) (n : Now) : Now := { n with d := { n.d with note := fun f => if g f then none else n.d.note f } }
def round (n : Now) (r : Round) : Now := pass face (inPass r.old) r.fails r.s r.ord (lose r.lost n)

/-- 1 if what the file rests on is another than at the last pass that had it, or its note was lost. -/
def changed (was : Nat → Option Key) (r : Round) (f : Nat) : Nat := if r.lost f = true ∨ f ∈ r.ord ∧ was f ≠ some (key face r.s f) then 1 else 0
def later (was : Nat → Option Key) (r : Round) : Nat → Option Key := fun f => if f ∈ r.ord then some (key face r.s f) else was f
def changes : (Nat → Option Key) → List Round → Nat → Nat
  | _, [], _ => 0
  | was, r :: rs, f => changed face was r f + changes (later face was r) rs f

/-- 1 if the file still has to be compiled for the key it had last. -/
def due (was : Nat → Option Key) (n : Now) (f : Nat) : Nat := if was f = none ∨ n.d.note f = was f then 0 else 1

theorem pass_other {s : Src} (old : Bool) (fails : Key → Bool) (x : Nat) (ord : List Nat) : ∀ {seen n}, Order s seen ord → Fine face s seen n → x ∉ ord →
    (pass face (inPass old) fails s ord n).d.note x = n.d.note x ∧ good x (pass face (inPass old) fails s ord n).log = good x n.log := by
  induction ord with
  | nil => intro seen n _ _ _; exact ⟨rfl, rfl⟩
  | cons f r ih =>
    intro seen n o h m
    have d := step_did face old fails h o.2.1
    have hx : x ≠ f := fun e => m (by simp [e])
    obtain ⟨a, b⟩ := ih o.2.2 (did_fine face h d) (fun e => m (by simp [e]))
    refine ⟨a.trans (d.other x hx).1, b.trans ?_⟩
    rcases d.self with ⟨_, _, _, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e, _⟩ <;> simp [e, good, Ne.symm hx]

/-- 1 if the note is not this key. -/
def miss (o : Option Key) (k : Key) : Nat := if o = some k then 0 else 1

/-- A file in the pass: it is compiled at most once, and only if its note is not its key. -/
theorem pass_self {s : Src} (old : Bool) (fails : Key → Bool) (x : Nat) (ord : List Nat) : ∀ {seen n}, Order s seen ord → Fine face s seen n → x ∈ ord →
    let n' := pass face (inPass old) fails s ord n
    good x n'.log + miss (n'.d.note x) (key face s x) ≤ good x n.log + miss (n.d.note x) (key face s x) := by
  induction ord with
  | nil => intro seen n _ _ m; simp at m
  | cons f r ih =>
    intro seen n o h m
    have d := step_did face old fails h o.2.1
    have h' := did_fine face h d
    by_cases hx : x = f
    · subst hx
      have nin : x ∉ r := by
        have : ∀ (r : List Nat) (seen : List Nat), x ∈ seen → Order s seen r → x ∉ r := by
          intro r; induction r with
          | nil => simp
          | cons g r ih => intro seen m o e; cases e with
            | head => exact o.1 m
            | tail _ e => exact ih (g :: seen) (by simp [m]) o.2.2 e
        exact this r _ (by simp) o.2.2
      obtain ⟨a, b⟩ := pass_other face old fails x r o.2.2 h' nin
      show good x (pass face (inPass old) fails s r _).log + miss ((pass face (inPass old) fails s r _).d.note x) _ ≤ _
      rw [a, b]
      rcases d.self with ⟨_, e, _, l⟩ | ⟨_, e, l, _⟩ | ⟨c, _, e, _, l⟩ | ⟨c, _, e, l, _⟩
      · simp [e, l, miss]
      · rw [e, l]; exact Nat.le_refl _
      · simp [e, l, c, good, miss]
      · simp [e, l, c, good, miss]
    · have := ih o.2.2 h' (by simpa [hx] using m)
      refine Nat.le_trans this ?_
      rw [(d.other x hx).1]
      have : good x (step face (inPass old) fails s n f).log = good x n.log := by
        rcases d.self with ⟨_, _, _, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e, _⟩ <;> simp [e, good, Ne.symm hx]
      rw [this]; exact Nat.le_refl _

theorem lose_true {n : Now} (g) (h : n.d.True) : (lose g n).d.True := fun f k e => by
  simp only [lose] at e; split at e
  · cases e
  · exact h f k e

theorem round_true {n : Now} {r : Round} (o : Order r.s [] r.ord) (h : n.d.True) : (round face n r).d.True :=
  (right face r.old r.fails o (lose_true r.lost h)).1

theorem round_once {n : Now} {r : Round} (o : Order r.s [] r.ord) (h : n.d.True) (was) (f : Nat) :
    good f (round face n r).log + due (later face was r) (round face n r) f ≤ good f n.log + due was n f + changed face was r f := by
  have fine : Fine face r.s [] (lose r.lost n) := ⟨lose_true r.lost h, by simp, by simp⟩
  by_cases m : f ∈ r.ord
  · have := pass_self face r.old r.fails f r.ord o fine m
    simp only [round, miss, due, later, changed, m, ite_true, true_and, reduceCtorEq, false_or] at this ⊢
    refine Nat.le_trans this ?_
    simp only [lose]
    by_cases l : r.lost f = true
    · simp [l]
    · by_cases c : was f = some (key face r.s f) <;> simp [c, l] <;> split <;> omega
  · obtain ⟨a, b⟩ := pass_other face r.old r.fails f r.ord o fine m
    have a : (round face n r).d.note f = if r.lost f then none else n.d.note f := a
    have b : good f (round face n r).log = good f n.log := b
    rw [b]; simp only [due, later, changed, m, ite_false, a, false_and, or_false]
    by_cases l : r.lost f = true
    · simp only [l, ite_true]; split <;> omega
    · simp [l]

theorem runs_once (rs : List Round) : ∀ {n : Now}, (∀ r ∈ rs, Order r.s [] r.ord) → n.d.True → ∀ was f,
    good f (rs.foldl (round face) n).log ≤ good f n.log + due was n f + changes face was rs f := by
  induction rs with
  | nil => intro n _ _ was f; simp only [List.foldl_nil, changes]; omega
  | cons r rs ih =>
    intro n o h was f
    have a := round_once face (o r (by simp)) h was f
    have b := ih (fun q m => o q (by simp [m])) (round_true face (o r (by simp)) h) (later face was r) f
    simp only [List.foldl_cons, changes]; omega

/-- **No needless compile.** Over any number of passes a file is compiled with success at most as often as what it rests on changed (its first time included) or a
restart took its note. So between two changes: at most once.
The same claim for another build system: S. Erdweg, M. Lichter, M. Weiel, A Sound and Optimal Incremental Build System with Dynamic Dependencies, OOPSLA 2015, Theorem 5.7. -/
theorem once {rs : List Round} {n : Now} (o : ∀ r ∈ rs, Order r.s [] r.ord) (h : n.d.True) (f : Nat) :
    good f (rs.foldl (round face) n).log ≤ good f n.log + changes face n.d.note rs f := by
  have := runs_once face rs o h n.d.note f; simpa [due] using this

/-- A pass goes through: what does not fail, and stands above nothing that fails, is `ok` in the end. (Without this a rule that compiles nothing would do.) -/
theorem complete {s : Src} (old : Bool) (fails : Key → Bool) (ord : List Nat) : ∀ {seen n}, Order s seen ord → Fine face s seen n →
    (∀ f ∈ ord, fails (key face s f) = false) → (∀ f ∈ seen, n.st f = .ok) → ∀ f ∈ ord ++ seen, (pass face (inPass old) fails s ord n).st f = .ok := by
  induction ord with
  | nil => intro seen n _ _ _ a f m; exact a f (by simpa using m)
  | cons g r ih =>
    intro seen n o h w a f m
    have d := step_did face old fails h o.2.1
    refine ih o.2.2 (did_fine face h d) (fun f m => w f (by simp [m])) (fun x hx => ?_) f (by simp at m ⊢; rcases m with m | m | m <;> simp [m])
    by_cases e : x = g
    · subst e; rcases d.self with ⟨b, _⟩ | ⟨_, _, _, i, m, b⟩ | ⟨_, b, _⟩ | ⟨_, _, _, _, b⟩
      · exact b
      · exact absurd (a i (o.2.1 i m)) b
      · exact b
      · rw [w x (by simp)] at b; cases b
    · rw [(d.other x e).2.2]; exact a x (by simpa [e] using hx)

/-! ## 6. A change touches no more than what sees it -/

/-- What the file shows can be another: its own face or its imports changed, or something it imports shows something else. -/
inductive Shown (a b : Src) : Nat → Prop
  | face {f} : face (a.text f) ≠ face (b.text f) → Shown a b f
  | imp {f} : a.imp f ≠ b.imp f → Shown a b f
  | above {f i} : i ∈ b.imp f → Shown a b i → Shown a b f
/-- The files a change from `a` to `b` touches: those edited, and those above a file that shows something else. -/
def Touched (a b : Src) (f : Nat) : Prop := a.text f ≠ b.text f ∨ a.imp f ≠ b.imp f ∨ ∃ i ∈ b.imp f, Shown face a b i

theorem shown (a b : Src) (f : Nat) (h : ¬ Shown face a b f) : shows face a f = shows face b f := by
  have : ∀ n f, b.rank f < n → ¬ Shown face a b f → shows face a f = shows face b f := by
    intro n; induction n with
    | zero => intro f h; omega
    | succ n ih =>
      intro f hn h
      have t : face (a.text f) = face (b.text f) := Classical.byContradiction fun e => h (.face e)
      have i : a.imp f = b.imp f := Classical.byContradiction fun e => h (.imp e)
      rw [shows_eq, shows_eq, t, i]; congr 1; apply List.map_congr_left; intro x m
      have := b.low f x m; exact ih x (by omega) fun e => h (.above m e)
  exact this _ f (Nat.lt_succ_self _) h

/-- **Everything outside keeps its key**, so its note stays right and it is not compiled. An edit, a put-back and a repair are all such a change. -/
theorem untouched (a b : Src) (f : Nat) (h : ¬ Touched face a b f) : key face a f = key face b f := by
  have t : a.text f = b.text f := Classical.byContradiction fun e => h (.inl e)
  have i : a.imp f = b.imp f := Classical.byContradiction fun e => h (.inr (.inl e))
  unfold key; rw [t, i]; congr 1; apply List.map_congr_left; intro x m
  exact shown face a b x fun e => h (.inr (.inr ⟨x, m, e⟩))

theorem changed_touched {a : Src} {was : Nat → Option Key} {r : Round} {f : Nat} (w : was f = some (key face a f)) (l : r.lost f = false) (h : changed face was r f ≠ 0) : Touched face a r.s f :=
  Classical.byContradiction fun e => h (by simp [changed, w, l, untouched face a r.s f e])

/-- How many files of `all` a run may compile with success: at every pass those whose key is new to them. -/
def moves (all : List Nat) : (Nat → Option Key) → List Round → Nat
  | _, [] => 0
  | was, r :: rs => (all.map (changed face was r)).sum + moves all (later face was r) rs

theorem sum_add (l : List Nat) (g h : Nat → Nat) : (l.map fun f => g f + h f).sum = (l.map g).sum + (l.map h).sum := by
  induction l with | nil => rfl | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
theorem sum_le (l : List Nat) (g h : Nat → Nat) (e : ∀ f, g f ≤ h f) : (l.map g).sum ≤ (l.map h).sum := by
  induction l with | nil => exact Nat.le_refl _ | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := e a; omega
theorem sum_changes (all : List Nat) (rs : List Round) : ∀ was, (all.map (changes face was rs)).sum = moves face all was rs := by
  induction rs with
  | nil => intro was; simp only [changes, moves]; induction all with | nil => rfl | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]
  | cons r rs ih => intro was; simp only [changes, moves, sum_add, ih]

/-- **The bound of a whole run**: successful compiles ≤ first compiles + at every later pass the files whose key changed (by `changed_touched` those that the
change touches) + the notes a restart took. -/
theorem whole_run {rs : List Round} {n : Now} (o : ∀ r ∈ rs, Order r.s [] r.ord) (h : n.d.True) (all : List Nat) :
    (all.map fun f => good f (rs.foldl (round face) n).log).sum ≤ (all.map fun f => good f n.log).sum + moves face all n.d.note rs := by
  rw [← sum_changes, ← sum_add]; exact sum_le _ _ _ fun f => once face o h f

/-! ## 7. The rule as it was, and tries -/

/-- `0 ← 1 ← … ← n`, each file imports the one before; `bottom` is the text of 0. -/
def chain (bottom : Nat) : Src where
  text f := if f = 0 then bottom else f
  imp f := if f = 0 then [] else [f - 1]
  rank f := f
  low f i h := by
    by_cases e : f = 0
    · simp [e] at h
    · simp [e] at h; omega
def empty : Now := ⟨⟨fun _ => none, fun _ => none, fun _ => none, []⟩, fun _ => .needs, []⟩
def never (_ : Key) : Bool := false
def before (old : Bool) : Mode := { cure := false, old := old }
/-- 0 and 1 are compiled; 0 is put back; the pass goes on to 2; then the pass over everything. -/
def story (m : Bool → Mode) : Now :=
  pass id (m false) never (chain 100) [0, 1, 2] (pass id (m true) never (chain 100) [0, 1, 2] (pass id (m true) never (chain 50) [0, 1] empty))

/-- **The old rule breaks "no needless compile"**: file 2 is compiled twice with success, with one and the same key, and nothing changed in between. -/
theorem before_twice : (story before).log.filter (·.1 == 2) = [(2, key id (chain 100) 2, .ok), (2, key id (chain 100) 2, .old)] := by decide
theorem cured_once : (story inPass).log.filter (·.1 == 2) = [(2, key id (chain 100) 2, .ok)] := by decide

/-- A search asks about one file: with `only` what has its present text stays as it is, however much changed below. -/
theorem same_stays {x : Facts} (o : x.old = true) (t : x.only = true) (e : x.same = true) (k : x.skip = false) : next true x ≠ .compile ∧ next true x ≠ .take := by
  unfold next; simp only [o, t, e, k]
  constructor <;> (repeat' split) <;> simp_all

/-- Files 1, 2, 3 are compiled, 0 is changed, and the question is file 4: the rule for passes compiles all five, with `only` the two that must be. -/
def question (m : Mode) : List Nat :=
  ((pass id m never (chain 100) [0, 1, 2, 3, 4] (pass id (inPass false) never (chain 50) [0, 1, 2, 3] empty)).log.map (·.1)).take 5
theorem question_pass : question (inPass true) = [4, 3, 2, 1, 0] := by decide
theorem question_only : question { only := true } = [4, 0, 3, 2, 1] := by decide   -- 4 and 0; the other three are from before

/-! ## 8. Broken off at any moment -/

inductive Write | off (f : Nat) | made (f : Nat) (k : Key) | on (f : Nat) (k : Key)
def Write.go (d : Disk) : Write → Disk
  | .off f => { d with note := put d.note f none }
  | .made f k => { d with made := put d.made f (some k) }
  | .on f k => { d with note := put d.note f (some k) }

/-- Note off, file, note on: wherever this is broken off, every note is true. -/
theorem broken_off {d : Disk} (h : d.True) (f k n) : (([Write.off f, .made f k, .on f k].take n).foldl Write.go d).True := by
  have other : ∀ {x j}, x ≠ f → d.note x = some j → d.made x = some j := fun _ e => h _ _ e
  match n with
  | 0 => exact h
  | 1 => intro x j e; by_cases hx : x = f <;> simp_all [Write.go, put]
  | 2 => intro x j e; by_cases hx : x = f <;> simp_all [Write.go, put]
  | n + 3 => intro x j e; by_cases hx : x = f <;> simp_all [Write.go, put]

/-- `fetch` as it is (the file first, the note over the old one): broken off in between, a note is false. -/
theorem fetch_breaks : ∃ (d : Disk) (f : Nat) (k : Key), d.True ∧ ¬ (([Write.made f k, .on f k].take 1).foldl Write.go d).True := by
  refine ⟨⟨fun _ => some (.mk 1 []), fun _ => some (.mk 1 []), fun _ => none, []⟩, 0, .mk 2 [], fun _ _ e => e, fun h => ?_⟩
  have := h 0 (.mk 1 []) rfl; revert this; decide

/-! ## 9. The run ends -/

theorem fewer (p : Nat → Bool) (l : List Nat) (h : l.any p = true) : (l.filter fun e => !p e).length < l.length := by
  obtain ⟨e, m, b⟩ := List.any_eq_true.1 h
  exact List.length_filter_lt_length_iff_exists.2 ⟨e, m, by simp [b]⟩

def rest (blamed : List Nat → Nat → Bool) (l : List Nat) : List Nat := l.filter fun e => !blamed l e

/-- Passes until nothing is blamed; what is blamed is taken back. `blamed`: any search, right or wrong. The number of edits still in falls with each pass. -/
def drive (blamed : List Nat → Nat → Bool) (edits : List Nat) : Nat :=
  if h : edits.any (blamed edits) = true then
    have : (rest blamed edits).length < edits.length := fewer _ _ h
    1 + drive blamed (rest blamed edits)
  else 1
termination_by edits.length

theorem ends (blamed : List Nat → Nat → Bool) : ∀ n edits, edits.length ≤ n → drive blamed edits ≤ edits.length + 1 := by
  intro n; induction n with
  | zero => intro edits h; have : edits = [] := List.length_eq_zero_iff.1 (by omega); subst this; unfold drive; simp
  | succ n ih =>
    intro edits h; unfold drive; split
    · rename_i a; have b : (rest blamed edits).length < edits.length := fewer _ _ a; have := ih (rest blamed edits) (by omega); show 1 + _ ≤ _; omega
    · omega
end Once
