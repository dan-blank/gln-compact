/-! No row of a list may vanish. A program is given rows and says for each what became of it: `done`, `put back`, `left alone` or `does not fit`, the last
three with a cause. `check` compares the two texts. If it says yes, every row that went in has exactly one fate and the table has no other row (`check_perm`,
`one_fate`, `sums`); it never says no without reason (`check_total`). `Act` is a run that can be stopped at any moment (`stops_keep`). `cells` is the text
that edits leave (`order_free`, `only_done`), `splice` the way `auto` makes it (`splice_ok`). Core only. -/
namespace Rows

inductive Fate | done | back | alone | unfit
  deriving DecidableEq, Repr

def Fate.parse : String → Option Fate
  | "done" => some .done
  | "put back" => some .back
  | "left alone" => some .alone
  | "does not fit" => some .unfit
  | _ => none

structure Line where
  fate : Fate
  cause : String
  row : String

/-- fate, tab, cause, tab, the row as it was given (it may have tabs itself). Only `done` needs no cause. -/
def Line.read (l : String) : Option Line :=
  match l.splitOn "\t" with
  | f :: c :: r :: more => (Fate.parse f).bind fun f => if f ≠ .done ∧ c = "" then none else some ⟨f, c, "\t".intercalate (r :: more)⟩
  | _ => none

def sort (l : List String) : List String := l.mergeSort (fun a b => decide (a ≤ b))

/-- The lines of the table, if they are the rows of the input, each once. -/
def check (input table : List String) : Option (List Line) :=
  (table.mapM Line.read).bind fun ls => if sort (ls.map (·.row)) = sort input then some ls else none

theorem sort_eq {a b : List String} : sort a = sort b ↔ a.Perm b := by
  constructor
  · intro h
    have hb : (sort b).Perm b := List.mergeSort_perm b _
    rw [← h] at hb
    exact (List.mergeSort_perm a _).symm.trans hb
  · intro h
    have srt (l : List String) : (sort l).Pairwise (fun a b => decide (a ≤ b) = true) :=
      List.pairwise_mergeSort (fun _ _ _ h k => by simp only [decide_eq_true_eq] at *; exact String.le_trans h k)
        (fun a b => by simpa using String.le_total a b) l
    refine List.Perm.eq_of_pairwise (fun a b _ _ h k => ?_) (srt a) (srt b)
      ((List.mergeSort_perm a _).trans (h.trans (List.mergeSort_perm b _).symm))
    simp only [decide_eq_true_eq] at h k; exact String.le_antisymm h k

/-- Yes: the rows of the table are those of the input, each as often as there. -/
theorem check_perm {input table ls} (h : check input table = some ls) :
    table.mapM Line.read = some ls ∧ (ls.map (·.row)).Perm input := by
  unfold check at h
  cases hm : table.mapM Line.read with
  | none => simp [hm] at h
  | some l =>
    simp only [hm, Option.bind_some] at h
    split at h
    · rename_i e; cases h; exact ⟨rfl, sort_eq.1 e⟩
    · cases h

/-- It never says no to a table that is right. -/
theorem check_total {input table ls} (hm : table.mapM Line.read = some ls) (h : (ls.map (·.row)).Perm input) : check input table = some ls := by
  simp [check, hm, sort_eq.2 h]

/-- Each row has one line in the table, and only one. -/
theorem one_fate {input table ls} (h : check input table = some ls) (once : input.Nodup) {r} (hr : r ∈ input) :
    ∃ l ∈ ls, l.row = r ∧ ∀ k ∈ ls, k.row = r → k = l := by
  have p := (check_perm h).2
  have nd : (ls.map (·.row)).Nodup := p.nodup_iff.2 once
  obtain ⟨l, hl, e⟩ := List.mem_map.1 (p.mem_iff.2 hr)
  refine ⟨l, hl, e, ?_⟩
  clear h p once
  induction ls with
  | nil => cases hl
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    intro k hk hr
    rcases List.mem_cons.1 hl with rfl | hl' <;> rcases List.mem_cons.1 hk with rfl | hk'
    · rfl
    · exact absurd (hr.trans e.symm) (nd.1 k hk')
    · exact absurd (e.trans hr.symm) (nd.1 l hl')
    · exact ih nd.2 hl' k hk' hr

/-- No row of the table was made up. -/
theorem none_new {input table ls} (h : check input table = some ls) {l} (hl : l ∈ ls) : l.row ∈ input :=
  (check_perm h).2.mem_iff.1 (List.mem_map_of_mem hl)

def count (f : Fate) (ls : List Line) : Nat := ls.countP (·.fate = f)

/-- The four numbers `auto` says add up to the rows it was given. -/
theorem sums {input table ls} (h : check input table = some ls) :
    input.length = count .done ls + count .back ls + count .alone ls + count .unfit ls := by
  have := (check_perm h).2.length_eq
  rw [← this, List.length_map]
  clear h this
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [count, List.length_cons, List.countP_cons] at *; cases hx : x.fate <;> simp <;> omega

/-! ## Stop and go on -/

/-- What a run does: it changes fates, writes its state down (all at once, by a rename), or is stopped and started again: then it goes on from what was
written, and from the input if nothing was. -/
inductive Act
  | turn (f : Line → Fate × String)
  | save
  | stop

structure State where
  now : List Line
  disk : Option (List Line)

def begin (input : List String) : List Line := input.map fun r => ⟨.done, "", r⟩

def act (input : List String) (s : State) : Act → State
  | .turn f => { s with now := s.now.map fun l => ⟨(f l).1, (f l).2, l.row⟩ }
  | .save => { s with disk := some s.now }
  | .stop => { s with now := s.disk.getD (begin input) }

theorem stops_keep (input : List String) (acts : List Act) :
    ((acts.foldl (act input) ⟨begin input, none⟩).now.map (·.row)) = input := by
  have b : (begin input).map (·.row) = input := by simp [begin, Function.comp_def]
  suffices ∀ s : State, s.now.map (·.row) = input → (∀ d, s.disk = some d → d.map (·.row) = input) →
      ((acts.foldl (act input) s).now.map (·.row)) = input from this _ b (by simp)
  induction acts with
  | nil => intro s h _; exact h
  | cons a as ih =>
    intro s h k
    refine ih _ ?_ ?_
    · cases a with
      | turn f => simpa [act, Function.comp_def] using h
      | save => exact h
      | stop => cases hd : s.disk with
        | none => simpa [act, hd] using b
        | some d => simpa [act, hd] using k d hd
    · cases a with
      | save => intro d e; cases e; exact h
      | turn f => exact k
      | stop => exact k

/-! ## The text -/

variable {α : Type}

structure Edit (α : Type) where
  start : Nat
  stop : Nat
  put : List α

/-- One sign of the old text (none: the end), whether it stays, and what is put before it. -/
structure Cell (α : Type) where
  old : Option α
  put : List α := []

def Edit.on (e : Edit α) (n : Nat) (c : Cell α) : Cell α :=
  ⟨if e.start ≤ n ∧ n < e.stop then none else c.old, if n = e.start then e.put else c.put⟩

def cells (text : List α) : List (Cell α) := text.map (⟨some ·, []⟩) ++ [⟨none, []⟩]
def apply (cs : List (Cell α)) (e : Edit α) : List (Cell α) := cs.mapIdx e.on
def flat (cs : List (Cell α)) : List α := cs.flatMap fun c => c.put ++ c.old.toList

/-- The text with these edits. -/
def result (text : List α) (es : List (Edit α)) : List α := flat (es.foldl apply (cells text))

/-- One ends before the other begins, and they do not begin at the same place. -/
def Before (a b : Edit α) : Prop := a.start < b.start ∧ a.stop ≤ b.start
def Apart (a b : Edit α) : Prop := Before a b ∨ Before b a

theorem apply_comm {a b : Edit α} (h : Apart a b) (cs : List (Cell α)) : apply (apply cs a) b = apply (apply cs b) a := by
  have ne : a.start ≠ b.start := by rcases h with h | h <;> (have := h.1; omega)
  simp only [apply, List.mapIdx_mapIdx]
  congr 1; funext n c
  simp only [Function.comp, Edit.on, Cell.mk.injEq]
  constructor
  · by_cases x : a.start ≤ n ∧ n < a.stop <;> by_cases y : b.start ≤ n ∧ n < b.stop <;> simp [x, y]
  · by_cases x : n = a.start <;> by_cases y : n = b.start <;> simp [x, y]
    all_goals (try omega)
    all_goals (intro z; omega)

/-- The order in which the edits are made does not matter. -/
theorem order_free (text : List α) {es fs : List (Edit α)} (p : es.Perm fs) (h : es.Pairwise Apart) : result text es = result text fs := by
  unfold result; congr 1
  suffices ∀ cs, es.foldl apply cs = fs.foldl apply cs from this _
  induction p with
  | nil => intro _; rfl
  | cons x _ ih => intro cs; exact ih (List.pairwise_cons.1 h).2 _
  | swap x y l =>
    intro cs
    have : Apart y x := (List.pairwise_cons.1 h).1 x (by simp)
    simp only [List.foldl_cons, apply_comm this]
  | trans p _ ih₁ ih₂ =>
    intro cs
    exact (ih₁ h cs).trans (ih₂ (p.pairwise h (fun h => h.symm)) cs)

/-- Exactly these edits: a sign that none of them covers is still there and in its place, a covered one is gone. -/
theorem only_done (text : List α) (es : List (Edit α)) (n : Nat) (hn : n < text.length) :
    ((es.foldl apply (cells text))[n]?).map (·.old) =
      some (if ∃ e ∈ es, e.start ≤ n ∧ n < e.stop then none else text[n]?) := by
  suffices ∀ cs : List (Cell α), ((es.foldl apply cs)[n]?).map (·.old) =
      (cs[n]?).map fun c => if ∃ e ∈ es, e.start ≤ n ∧ n < e.stop then none else c.old by
    rw [this]; simp [cells, List.getElem?_append_left, hn]
  induction es with
  | nil => intro cs; simp
  | cons e es ih =>
    intro cs
    rw [List.foldl_cons, ih]
    cases h : cs[n]? with
    | none => simp [apply, h]
    | some c =>
      by_cases x : e.start ≤ n ∧ n < e.stop <;> by_cases y : ∃ e ∈ es, e.start ≤ n ∧ n < e.stop <;> simp [apply, h, Edit.on, x, y]

/-- What `auto` does (edit.rs): from the front, what stands before the edit, what it puts there, and on behind its end. `done`: so far it has come. -/
def splice (done : Nat) (rest : List α) : List (Edit α) → List α
  | [] => rest
  | e :: es => rest.take (e.start - done) ++ e.put ++ splice e.stop (rest.drop (e.stop - done)) es

private def all (es : List (Edit α)) (n : Nat) (c : Cell α) : Cell α := es.foldl (fun c e => e.on n c) c
private def from' (k : Nat) (rest : List α) (es : List (Edit α)) : List α := flat ((cells rest).mapIdx fun i => all es (i + k))

private theorem fold_apply (es : List (Edit α)) : ∀ cs : List (Cell α), es.foldl apply cs = cs.mapIdx (all es) := by
  induction es with
  | nil => intro cs; exact (List.mapIdx_eq_iff.2 fun i => by cases h : cs[i]? <;> simp [all, h]).symm
  | cons e es ih => intro cs; rw [List.foldl_cons, ih, apply, List.mapIdx_mapIdx]; rfl

private theorem cells_cons (a : α) (rest) : cells (a :: rest) = ⟨some a, []⟩ :: cells rest := rfl

private theorem from_cons (k : Nat) (a : α) (rest) (es : List (Edit α)) :
    from' k (a :: rest) es = (all es k ⟨some a, []⟩).put ++ (all es k ⟨some a, []⟩).old.toList ++ from' (k + 1) rest es := by
  simp [from', flat, cells_cons, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1 k]

private theorem all_later {es : List (Edit α)} {n : Nat} (h : ∀ e ∈ es, n < e.start) (c : Cell α) : all es n c = c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    have := h e (by simp)
    rw [all, List.foldl_cons, ← all, ih (fun e he => h e (by simp [he]))]
    simp only [Edit.on]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem skip (es : List (Edit α)) : ∀ (m k : Nat) (rest : List α), (∀ e ∈ es, k + m ≤ e.start) → m ≤ rest.length →
    from' k rest es = rest.take m ++ from' (k + m) (rest.drop m) es
  | 0, k, rest, _, _ => by simp
  | m + 1, k, [], _, h => by simp at h
  | m + 1, k, a :: rest, h, l => by
    rw [from_cons, all_later (fun e he => by have := h e he; omega),
      skip es m (k + 1) rest (fun e he => by have := h e he; omega) (by simpa using l)]
    simp [Nat.add_assoc, Nat.add_comm 1 m]

private theorem over (e : Edit α) (es : List (Edit α)) (h : ∀ f ∈ es, e.stop ≤ f.start) : ∀ (m k : Nat) (rest : List α), k + m = e.stop →
    e.start < k → m ≤ rest.length → from' k rest (e :: es) = from' e.stop (rest.drop m) es
  | 0, k, rest, hk, hs, _ => by
    have : (fun i => all (e :: es) (i + k)) = fun i => all es (i + k) := by
      funext i c
      rw [all, List.foldl_cons, ← all]; congr 1
      simp only [Edit.on]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [from', this]; simp at hk; subst hk; simp
  | m + 1, k, [], _, _, l => by simp at l
  | m + 1, k, a :: rest, hk, hs, l => by
    have : all (e :: es) k ⟨some a, []⟩ = ⟨none, []⟩ := by
      rw [all, List.foldl_cons, ← all, all_later (fun f hf => by have := h f hf; omega)]
      simp only [Edit.on]; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    rw [from_cons, this, over e es h m (k + 1) rest (by omega) (by omega) (by simpa using l)]
    simp

private theorem head (e : Edit α) (es : List (Edit α)) (rest : List α) (h : ∀ f ∈ es, e.start < f.start ∧ e.stop ≤ f.start) (w : e.start ≤ e.stop)
    (l : e.stop - e.start ≤ rest.length) :
    from' e.start rest (e :: es) = e.put ++ from' e.stop (rest.drop (e.stop - e.start)) es := by
  by_cases z : e.start = e.stop
  · have shape : ∀ c : Cell α, ∀ cs, flat ((c :: cs).mapIdx fun i => all (e :: es) (i + e.start)) =
        e.put ++ c.old.toList ++ flat (cs.mapIdx fun i => all es (i + 1 + e.start)) := by
      intro c cs
      have rst : (fun i => all (e :: es) (i + 1 + e.start)) = fun i => all es (i + 1 + e.start) := by
        funext i d
        rw [all, List.foldl_cons, ← all]; congr 1
        simp only [Edit.on]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have fst : all (e :: es) (0 + e.start) c = ⟨c.old, e.put⟩ := by
        rw [all, List.foldl_cons, ← all, all_later (fun f hf => by have := h f hf; omega)]
        simp only [Edit.on]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [List.mapIdx_cons, fst, rst, flat, List.flatMap_cons]
    have shape' : ∀ c : Cell α, c.put = [] → ∀ cs, flat ((c :: cs).mapIdx fun i => all es (i + e.start)) =
        c.old.toList ++ flat (cs.mapIdx fun i => all es (i + 1 + e.start)) := by
      intro c hc cs
      simp only [List.mapIdx_cons, all_later (n := 0 + e.start) (fun f hf => by have := h f hf; omega), flat, List.flatMap_cons, hc, List.nil_append]
    rw [← z]; simp only [Nat.sub_self, List.drop_zero, from']
    cases rest with
    | nil => rw [show cells ([] : List α) = ⟨none, []⟩ :: [] from rfl, shape, shape' _ rfl]; simp
    | cons a r => rw [cells_cons, shape, shape' _ rfl]; simp
  · cases rest with
    | nil => simp at l; omega
    | cons a r =>
      have : all (e :: es) e.start ⟨some a, []⟩ = ⟨none, e.put⟩ := by
        rw [all, List.foldl_cons, ← all, all_later (fun f hf => (h f hf).1)]
        simp only [Edit.on]; rw [ite_eq_left (by omega)]; simp
      have m : e.stop - e.start = (e.stop - e.start - 1) + 1 := by omega
      rw [from_cons, this, over e es (fun f hf => (h f hf).2) (e.stop - e.start - 1) (e.start + 1) r (by omega) (by omega)
        (by simp at l; omega), m, List.drop_succ_cons]
      simp

private theorem splice_from : ∀ (es : List (Edit α)) (k : Nat) (rest : List α), es.Pairwise Before →
    (∀ e ∈ es, k ≤ e.start ∧ e.start ≤ e.stop ∧ e.stop ≤ k + rest.length) → splice k rest es = from' k rest es
  | [], k, rest, _, _ => by
    have := skip ([] : List (Edit α)) rest.length k rest (by simp) (Nat.le_refl _)
    rw [this]; simp [splice, from', flat, cells, all]
  | e :: es, k, rest, p, h => by
    have ⟨h₁, h₂, h₃⟩ := h e (by simp)
    have ⟨q, p'⟩ := List.pairwise_cons.1 p
    rw [splice, skip (e :: es) (e.start - k) k rest
      (fun f hf => by rcases List.mem_cons.1 hf with rfl | hf; omega; have := (q f hf).1; omega) (by omega)]
    rw [show k + (e.start - k) = e.start by omega, head e es _ q h₂ (by simp; omega), List.drop_drop,
      show e.start - k + (e.stop - e.start) = e.stop - k by omega,
      splice_from es e.stop _ p' (fun f hf => ⟨(q f hf).2, (h f (by simp [hf])).2.1, by have := (h f (by simp [hf])).2.2; simp; omega⟩)]
    simp

/-- What `auto` writes is the text with exactly these edits, in whatever order they came. -/
theorem splice_ok (text : List α) {es sorted : List (Edit α)} (p : es.Perm sorted) (s : sorted.Pairwise Before)
    (h : ∀ e ∈ es, e.start ≤ e.stop ∧ e.stop ≤ text.length) : splice 0 text sorted = result text es := by
  have ap : sorted.Pairwise Apart := s.imp Or.inl
  rw [order_free text p (p.symm.pairwise ap fun h => h.symm), splice_from sorted 0 text s
    (fun e he => ⟨Nat.zero_le _, by simpa using h e (p.mem_iff.2 he)⟩), result, fold_apply]
  rfl

end Rows
