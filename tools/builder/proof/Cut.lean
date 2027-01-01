/- A power cut at any moment, any number of times: what the disk may show afterwards, and which results may still count.
Core Lean only. `Big.lean` proves "stopped at any moment" for writes that all arrive, in order. Here they may be lost, torn and swapped.
Two rules: by a sync and the clock (`build.py` until now), and by the sum of the contents (`.sum`). -/
namespace Cut

/-! ## The disk. A holder is what has a note of its own: a module in OUT, or an address in the store. A name points at an inode; a hard link is a second name for it -/

/-- `note`: `.key` (for the store: the renamed folder). `name h p`: part `p` of `h` (`.olean`, `.olean.private`, `.ilean`, notes ..). `V`: what a note says. -/
structure Disk (V C : Type) where
  note : Nat → Option V
  name : Nat → Nat → Option Nat
  data : Nat → Option C

inductive Write (V C : Type)
  | note (h : Nat) (v : Option V)          -- written, or removed
  | name (h p : Nat) (i : Option Nat)      -- rename, hard link, removed
  | data (i : Nat) (c : C)

variable {V C K S : Type}
def put {A : Type} (f : Nat → A) (i : Nat) (a : A) : Nat → A := fun j => if j = i then a else f j
def Write.go (d : Disk V C) : Write V C → Disk V C
  | .note h v => { d with note := put d.note h v }
  | .name h p i => { d with name := put d.name h (put (d.name h) p i) }
  | .data i c => { d with data := put d.data i (some c) }

/-- What the running system sees after the first `n` writes. -/
def seen (d : Disk V C) (ws : List (Write V C)) (n : Nat) : Disk V C := (ws.take n).foldl Write.go d

theorem seen_succ (d : Disk V C) (ws : List (Write V C)) (n : Nat) : seen d ws (n+1) = match ws[n]? with | some w => w.go (seen d ws n) | none => seen d ws n := by
  unfold seen; rw [List.take_add_one]
  cases ws[n]? <;> simp

/-- **What a cut may leave.** `s`: the number of writes before the last finished sync. Every note and every name shows its state of SOME moment since then, each its own
(`a`, `b`): so any write may be lost, in any order. A note written since then may also be torn: then nobody can read it (`none`). The contents of an inode
written since then may be ANYTHING: empty, zeros, half. Only what was not written since the sync is certain.
Not in this model: after a failed sync the cache can hold what the disk never got: A. Rebello et al., Can Applications Recover from fsync Failures?, USENIX ATC 2020, https://www.usenix.org/system/files/atc20-rebello.pdf. -/
structure After (d : Disk V C) (ws : List (Write V C)) (s : Nat) (a : Nat → Nat) (b : Nat → Nat → Nat) (e : Disk V C) : Prop where
  late : ∀ h, s ≤ a h ∧ ∀ p, s ≤ b h p
  note : ∀ h, e.note h = (seen d ws (a h)).note h ∨ e.note h = none ∧ ∃ (q : Nat) (v : Option V), s ≤ q ∧ ws[q]? = some (.note h v)
  name : ∀ h p, e.name h p = (seen d ws (b h p)).name h p
  data : ∀ i, (∀ (q : Nat) (c : C), s ≤ q → ws[q]? ≠ some (.data i c)) → e.data i = (seen d ws s).data i

/-- What `h` has is what a compile of `k` gives, all parts of it (`none`: `k` has no such part). -/
def Right (res : K → Nat → Option C) (e : Disk V C) (h : Nat) (k : K) : Prop := ∀ p, (e.name h p).map e.data = (res k p).map some

/-! ## Rule 1: sync and clock. A note says the key and the clock time of its writing. It counts if that is before the time `t` in `OUT/synced` -/

/-- What the builder has to keep, each for itself. Who checks it: see the report. -/
structure Keeps (res : K → Nat → Option C) (d : Disk (K × Nat) C) (ws : List (Write (K × Nat) C)) : Prop where
  truth : ∀ n h k τ, (seen d ws n).note h = some (k, τ) → Right res (seen d ws n) h k        -- no cut: every note is true at every moment (Big: stop_true)
  fresh : ∀ n h p i q c, (seen d ws n).name h p = some i → n ≤ q → ws[q]? ≠ some (.data i c)   -- what has a name is never written again: `.new`, then rename
  off : ∀ q h p i, ws[q]? = some (.name h p i) → (seen d ws q).note h = none                    -- first the note goes, then the files change
/-- The clock did not go back behind the last sync. -/
def Clock (ws : List (Write (K × Nat) C)) (s t : Nat) : Prop := ∀ q h k τ, s ≤ q → ws[q]? = some (.note h (some (k, τ))) → t ≤ τ
/-- The file system keeps the order of names: is a new name on disk, then so is everything done to the note before it. -/
def Ordered (a : Nat → Nat) (b : Nat → Nat → Nat) : Prop := ∀ h p, b h p ≤ a h

theorem note_old {d : Disk (K × Nat) C} {ws s t} (c : Clock ws s t) {h k τ} (l : τ < t) : ∀ j, (seen d ws (s+j)).note h = some (k, τ) →
    ∀ i, i ≤ j → (seen d ws (s+i)).note h = some (k, τ) := by
  intro j; induction j with
  | zero => intro e i hi; obtain rfl : i = 0 := by omega
            exact e
  | succ j ih =>
    intro e i hi
    by_cases x : i = j+1
    · subst x; exact e
    · refine ih ?_ i (by omega)
      rw [← Nat.add_assoc, seen_succ] at e
      cases g : ws[s+j]? with
      | none => simpa [g] using e
      | some w =>
        rw [g] at e
        cases w with
        | note h' v =>
          by_cases y : h = h'
          · subst y; simp [Write.go, put] at e; subst e
            exact absurd (c (s+j) h k τ (by omega) g) (by omega)
          · simpa [Write.go, put, y] using e
        | name h' p i => simpa [Write.go] using e
        | data i c => simpa [Write.go] using e

theorem name_old {res : K → Nat → Option C} {d : Disk (K × Nat) C} {ws s h} (K' : Keeps res d ws) (p : Nat) : ∀ j,
    (∀ i, i < j → (seen d ws (s+i)).note h ≠ none) → (seen d ws (s+j)).name h p = (seen d ws s).name h p := by
  intro j; induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro e; rw [← ih fun i hi => e i (by omega), ← Nat.add_assoc, seen_succ]
    cases g : ws[s+j]? with
    | none => rfl
    | some w =>
      cases w with
      | note h' v => rfl
      | data i c => rfl
      | name h' p' i =>
        by_cases y : h = h'
        · subst y; exact absurd (K'.off _ _ _ _ g) (e j (by omega))
        · simp [Write.go, put, y]

/-- **No damaged and no old result counts** (rule 1). Not said: that the disk keeps its word (`After`), that `t` was read before the sync, that `synced` is whole. -/
theorem sync_right {res : K → Nat → Option C} {d : Disk (K × Nat) C} {ws s t a b e} (A : After d ws s a b e) (K' : Keeps res d ws) (c : Clock ws s t) (o : Ordered a b)
    {h k τ} (n : e.note h = some (k, τ)) (l : τ < t) : Right res e h k := by
  have n' : (seen d ws (a h)).note h = some (k, τ) := by
    cases A.note h with
    | inl x => rw [← x]; exact n
    | inr x => rw [x.1] at n; simp at n
  have sa := (A.late h).1
  have old := note_old c l (a h - s) (by rwa [Nat.add_sub_cancel' sa])
  have s0 : (seen d ws s).note h = some (k, τ) := old 0 (by omega)
  intro p
  have sb := (A.late h).2 p; have ob := o h p
  have nm : e.name h p = (seen d ws s).name h p := by
    rw [A.name, ← name_old (s := s) K' p (b h p - s) (fun i hi => by rw [old i (by omega)]; simp), Nat.add_sub_cancel' sb]
  rw [← K'.truth s h k τ s0 p, nm]
  cases g : (seen d ws s).name h p with
  | none => rfl
  | some i => simp [A.data i fun q c hq => K'.fresh s h p i q c g hq]

/-- **Lost is at most what was begun or noted since the last sync** (and what is not older than `t`: the last second before it). -/
theorem sync_keeps {d : Disk (K × Nat) C} {ws s a b e} (A : After d ws s a b e) {h v} (n : (seen d ws s).note h = some v)
    (u : ∀ q v', s ≤ q → ws[q]? ≠ some (.note h v')) : e.note h = some v := by
  have k : ∀ j, (seen d ws (s+j)).note h = (seen d ws s).note h := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← Nat.add_assoc, seen_succ]
      cases g : ws[s+j]? with
      | none => rfl
      | some w =>
        cases w with
        | note h' v' => by_cases y : h = h'
                        · subst y; exact absurd g (u _ _ (by omega))
                        · simp [Write.go, put, y]
        | _ => rfl
  cases A.note h with
  | inl x => rw [x, ← n, ← k (a h - s), Nat.add_sub_cancel' (A.late h).1]
  | inr x => obtain ⟨_, q, v', g, x⟩ := x; exact absurd x (u q v' g)

/-! ### Each condition is needed: without it a note counts and its file is not its result. Key `k` gives part 0 with contents `k` -/
def one : Nat → Nat → Option Nat := fun k p => if p = 0 then some k else none
def nil : Disk (Nat × Nat) Nat := ⟨fun _ => none, fun _ _ => none, fun _ => none⟩
/-- Holder 0 has a true result of key 1, on disk since long; holder 1 (the store) has it too, by a hard link. -/
def base : Disk (Nat × Nat) Nat := ⟨fun h => if h < 2 then some (1, 0) else none, fun h p => if h < 2 ∧ p = 0 then some 0 else none, fun i => if i = 0 then some 1 else none⟩
def make : List (Write (Nat × Nat) Nat) := [.data 0 7, .name 0 0 (some 0), .note 0 (some (7, 5))]
def again : List (Write (Nat × Nat) Nat) := [.note 0 none, .data 1 2, .name 0 0 (some 1), .note 0 (some (2, 20))]

/-- **The clock set back** (sync at 10, note written later "at 5"), or **`synced` lost and everything counted**: the note is there, its file is torn. -/
theorem clock_needed : ∃ a b e, After nil make 0 a b e ∧ Ordered a b ∧ e.note 0 = some (7, 5) ∧ ¬ Right one e 0 7 := by
  refine ⟨fun _ => 3, fun _ _ => 3, { seen nil make 3 with data := fun _ => none }, ⟨fun _ => by simp, fun _ => .inl rfl, fun _ _ => rfl, fun i h => ?_⟩, fun _ _ => by simp, rfl, fun r => ?_⟩
  · simp [seen, nil]
  · have := r 0; simp [seen, make, nil, Write.go, put, one] at this

/-- **Names out of order**: the new file is on disk, the removal of the old note is not. Right clock, right sync, and the note of key 1 speaks for a file of key 2. -/
theorem order_needed : ∃ a b e, After base again 0 a b e ∧ Clock again 0 10 ∧ e.note 0 = some (1, 0) ∧ ¬ Right one e 0 1 := by
  refine ⟨fun _ => 0, fun _ _ => 3, { seen base again 3 with note := base.note }, ⟨fun _ => by simp, fun _ => .inl rfl, fun _ _ => rfl, fun i h => ?_⟩, ?_, rfl, fun r => ?_⟩
  · have : i ≠ 1 := fun x => h 1 2 (by omega) (by simp [again, x])
    simp [seen, again, base, Write.go, put, this]
  · intro q h k τ _ g
    match q with
    | 0 | 1 | 2 => simp [again] at g
    | 3 => simp [again] at g; omega
    | n+4 => simp [again] at g
  · have := r 0; simp [seen, again, base, Write.go, put, one] at this

/-- **A file written in place**: holder 0 is compiled again into the same inode; the store has a second name for it, its note is old and it is damaged. No cut needed. -/
theorem fresh_needed : (seen base [.note 0 none, .data 0 2] 2).note 1 = some (1, 0) ∧ ¬ Right one (seen base [.note 0 none, .data 0 2] 2) 1 1 := by
  refine ⟨rfl, fun r => ?_⟩; have := r 0; simp [seen, base, Write.go, put, one] at this

/-! ## Rule 2: the sum of the contents. A note says the key and the sum of every part. It counts if every part has that sum now -/

/-- The note was written after a compile of its key: its sums are those of the result. -/
def Honest (res : K → Nat → Option C) (sum : C → S) (v : K × (Nat → Option S)) : Prop := ∀ p, v.2 p = (res v.1 p).map sum
/-- The check, on what is read from the disk now. A name without contents counts as damaged. -/
def Fits (sum : C → S) (e : Disk (K × (Nat → Option S)) C) (h : Nat) (v : K × (Nat → Option S)) : Prop := ∀ p, (e.name h p).map (fun i => (e.data i).map sum) = (v.2 p).map some

/-- **No damaged and no old result counts** (rule 2), on ANY disk `e`: no sync, no order, no clock, no rule about links is used. Only: a note that can be read is one that
was written (`w`: it carries a sum of its own), and no wrong contents have the sum of a result (`u`: SHA-256). -/
theorem sum_right {res : K → Nat → Option C} {sum : C → S} {e : Disk (K × (Nat → Option S)) C} (w : ∀ h v, e.note h = some v → Honest res sum v)
    (u : ∀ k p r i c, res k p = some r → e.data i = some c → sum c = sum r → c = r) {h v} (n : e.note h = some v) (f : Fits sum e h v) : Right res e h v.1 := by
  intro p; have f := f p; rw [w h v n p] at f
  cases x : e.name h p with
  | none => cases y : res v.1 p <;> simp_all
  | some i =>
    cases y : res v.1 p with
    | none => simp_all
    | some r => cases z : e.data i with
      | none => simp_all
      | some c => simp only [x, y, z, Option.map_some, Option.some.injEq] at f ⊢; exact u _ _ _ _ _ y z f

/-- **After a cut the notes are honest again**: what `After` leaves is a note of some moment or none. So `w` holds after every cut if it held at every moment before. -/
theorem honest_after {res : K → Nat → Option C} {sum : C → S} {d : Disk (K × (Nat → Option S)) C} {ws s a b e} (A : After d ws s a b e)
    (w : ∀ n h v, (seen d ws n).note h = some v → Honest res sum v) : ∀ h v, e.note h = some v → Honest res sum v := by
  intro h v n
  cases A.note h with
  | inl x => exact w _ h v (x ▸ n)
  | inr x => rw [x.1] at n; simp at n

/-- **Nothing whole is lost** (rule 2): every right result with a readable honest note counts, also one made after the last sync. -/
theorem sum_keeps {res : K → Nat → Option C} {sum : C → S} {e : Disk (K × (Nat → Option S)) C} {h v} (w : Honest res sum v) (r : Right res e h v.1) : Fits sum e h v := by
  intro p; rw [w p]; have r := r p
  cases x : e.name h p with
  | none => cases y : res v.1 p <;> simp_all
  | some i => cases y : res v.1 p <;> simp_all

/-- **The key belongs into the note with the sums**: sums alone fit an old file (key 1) as well as a new one, and then the present key 2 would be given to it. -/
theorem key_needed : ∃ (e : Disk (Nat × (Nat → Option Nat)) Nat) (v : Nat × (Nat → Option Nat)), Honest one id v ∧ Fits id e 0 v ∧ ¬ Right one e 0 2 := by
  refine ⟨⟨fun _ => none, fun _ p => if p = 0 then some 0 else none, fun _ => some 1⟩, (1, one 1), fun p => by simp, fun p => ?_, fun r => ?_⟩
  · by_cases x : p = 0 <;> simp [one, x]
  · have := r 0; simp [one] at this

/-! ## Any number of cuts, also during the clean-up -/

/-- The clean-up only removes notes; broken off anywhere, some of them are still there or are there again. -/
def Less (e e' : Disk V C) : Prop := (∀ h, e'.note h = e.note h ∨ e'.note h = none) ∧ e'.name = e.name ∧ e'.data = e.data

/-- **A second cut during the clean-up changes nothing**: whatever rule `R` made every counted note right, it does so on what is left. The mark must stay the old one until
the clean-up is on disk (`synced()` syncs first, then writes the mark). -/
theorem clean_again {res : K → Nat → Option C} {key : V → K} {R : V → Prop} {e e' : Disk V C} (l : Less e e') (g : ∀ h v, e.note h = some v → R v → Right res e h (key v)) :
    ∀ h v, e'.note h = some v → R v → Right res e' h (key v) := by
  intro h v n r p
  cases l.1 h with
  | inl x => rw [l.2.1, l.2.2]; exact g h v (x ▸ n) r p
  | inr x => rw [x] at n; simp at n

/-- **Any number of runs and cuts** (rule 1). `Ends d e`: from disk `d` with a run, a cut and a clean-up to `e`. In a run every note stays true if all were true at its start
(`Big.stop_true`: `run`). Then after every cut and clean-up every note is true. -/
inductive Story (res : K → Nat → Option C) : Disk (K × Nat) C → Prop
  | start {d} (t : ∀ h k τ, d.note h = some (k, τ) → Right res d h k) : Story res d
  | cut {d ws s t a b e e'} (before : Story res d) (run : (∀ h k τ, d.note h = some (k, τ) → Right res d h k) → Keeps res d ws) (c : Clock ws s t) (A : After d ws s a b e)
      (o : Ordered a b) (l : Less e e') (gone : ∀ h k τ, e'.note h = some (k, τ) → τ < t) : Story res e'

theorem story {res : K → Nat → Option C} {d : Disk (K × Nat) C} (s : Story res d) : ∀ h k τ, d.note h = some (k, τ) → Right res d h k := by
  induction s with
  | start t => exact t
  | cut _ run c A o l gone ih =>
    intro h k τ n
    exact clean_again (key := Prod.fst) (R := fun v => v.2 < _) l (fun h v n r => sync_right A (run ih) c o n r) h (k, τ) n (gone h k τ n)


/-! ## What `auto` keeps: `tool/auto/general/src/store.rs`
A batch is written in three steps, each on disk before the next begins: the notes, one row (batch, file, sum) at the end of `written.tsv` for each file; the new contents, beside
the old ones (new inodes); the names (rename, remove). Here `note r` is row number `r`, `name f 0` is file `f`. A tree says what each file holds (`none`: there is no such file, or
nobody can read it: `sum(fs::read(..).ok())` makes no difference between them) -/
section Store
abbrev Tree (C : Type) := Nat → Option C
abbrev Row (S : Type) := Nat × Nat × Option S
abbrev Batch (C : Type) := List (Nat × Option C)
def see (e : Disk V C) : Tree C := fun f => (e.name f 0).bind e.data
/-- The tree after a batch. -/
def new (t : Tree C) (b : Batch C) : Tree C := fun f => match b.find? (·.1 == f) with | some x => x.2 | none => t f
/-- The rows of file `f`. -/
def of (l : List (Row S)) (f : Nat) : List (Row S) := l.filter (·.2.1 == f)
/-- `Notes::promise`: of a file the notes do not know yet first what is there, then what is to come. -/
def rows (sum : C → S) (k : Nat) (l : List (Row S)) (t : Tree C) (b : Batch C) : List (Row S) :=
  b.flatMap fun x => (if of l x.1 = [] then [(k, x.1, (t x.1).map sum)] else []) ++ [(k, x.1, x.2.map sum)]
/-- `look`: file `f`, seen with sum `s`, passes: the last row of `f` says so; or that row is of the last batch and the row of `f` before it says so. `c`: what stands for "the row
before it" if there is none: the row itself (`true`), or "no file" (`false`: the program as it is, `or_insert((n, GONE, GONE))`). -/
def Pass (c : Bool) (l : List (Row S)) (f : Nat) (s : Option S) : Prop := ∀ x, (of l f).getLast? = some x →
  s = x.2.2 ∨ l.getLast?.map (·.1) = some x.1 ∧ s = match (of l f).dropLast.getLast? with | some y => y.2.2 | none => if c then x.2.2 else none
/-- `k` batches are done, the tree is `t` and the notes say so. -/
structure Full (sum : C → S) (k : Nat) (t : Tree C) (l : List (Row S)) : Prop where
  low : ∀ r ∈ l, r.1 ≤ k
  says : ∀ f x, (of l f).getLast? = some x → x.2.2 = (t f).map sum

theorem of_append (l p : List (Row S)) (f : Nat) : of (l ++ p) f = of l f ++ of p f := by simp [of]
theorem low_rows {sum : C → S} {k l t} {b : Batch C} : ∀ r ∈ rows sum k l t b, r.1 = k := by
  intro r h; simp only [rows, List.mem_flatMap, List.mem_append] at h
  obtain ⟨x, _, h | h⟩ := h
  · split at h <;> simp_all
  · simp_all

/-- The rows of one file in a batch: none, or what is there (if it is new to the notes) and what is to come. -/
theorem of_rows {sum : C → S} {k l t f} : ∀ {b : Batch C}, (b.map (·.1)).Nodup →
    of (rows sum k l t b) f = [] ∧ new t b f = t f ∨
    of (rows sum k l t b) f = (if of l f = [] then [(k, f, (t f).map sum)] else []) ++ [(k, f, (new t b f).map sum)]
  | [], _ => .inl ⟨rfl, rfl⟩
  | (g, c) :: b, n => by
    have n' := List.nodup_cons.1 n
    have e : rows sum k l t ((g, c) :: b) = ((if of l g = [] then [(k, g, (t g).map sum)] else []) ++ [(k, g, c.map sum)]) ++ rows sum k l t b := by simp [rows]
    rw [e, of_append]
    by_cases x : g = f
    · subst x
      have z : of (rows sum k l t b) g = [] := by
        simp only [of, List.filter_eq_nil_iff, rows, List.mem_flatMap, List.mem_append]
        rintro r ⟨y, hy, h⟩ q
        apply n'.1; refine List.mem_map.2 ⟨y, hy, ?_⟩
        rcases h with h | h
        · split at h <;> simp_all
        · simp_all
      right; rw [z]; simp only [new, List.find?_cons, beq_self_eq_true, List.append_nil]
      split <;> simp [of]
    · have z : of ((if of l g = [] then [(k, g, (t g).map sum)] else []) ++ [(k, g, c.map sum)]) f = [] := by
        split <;> simp [of, x]
      have w : new t ((g, c) :: b) f = new t b f := by simp [new, x]
      rw [z, w]; simpa using of_rows n'.2

theorem full_next {sum : C → S} {k t l} {b : Batch C} (F : Full sum k t l) (n : (b.map (·.1)).Nodup) : Full sum (k+1) (new t b) (l ++ rows sum (k+1) l t b) := by
  constructor
  · intro r h; rcases List.mem_append.1 h with h | h
    · have := F.low r h; omega
    · exact Nat.le_of_eq (low_rows r h)
  · intro f x h; rw [of_append] at h
    rcases of_rows (sum := sum) (k := k+1) (l := l) (t := t) (f := f) n with ⟨a, e⟩ | a
    · rw [a, List.append_nil] at h; rw [e]; exact F.says f x h
    · rw [a, ← List.append_assoc] at h; simp at h; rw [← h]

/-- What the last row of `f` says when the notes broke off anywhere in batch `k+1`, also with holes (`p`: some of its rows). -/
theorem broken_off {sum : C → S} {k t l p} {b : Batch C} {s : Option S} {f} (F : Full sum k t l) (n : (b.map (·.1)).Nodup) (h : p.Sublist (rows sum (k+1) l t b)) (q : p ≠ [])
    (kn : of (l ++ p) f ≠ []) (P : Pass true (l ++ p) f s) : s = (t f).map sum ∨ s = (new t b f).map sum := by
  obtain ⟨x, hx⟩ : ∃ x, (of (l ++ p) f).getLast? = some x := by cases g : (of (l ++ p) f).getLast? with
    | none => simp at g; exact absurd g kn
    | some x => exact ⟨x, rfl⟩
  have P := P x hx
  have la : (l ++ p).getLast?.map (·.1) = some (k+1) := by
    obtain ⟨r, hr⟩ : ∃ r, p.getLast? = some r := by cases g : p.getLast? with
      | none => simp at g; exact absurd g q
      | some r => exact ⟨r, rfl⟩
    rw [List.getLast?_append, hr]; simp [low_rows r (h.subset (List.mem_of_getLast? hr))]
  rw [la] at P; rw [of_append] at P hx
  have hs : (of p f).Sublist (of (rows sum (k+1) l t b) f) := h.filter _
  have old : of p f = [] → s = (t f).map sum := by
    intro z; rw [z, List.append_nil] at hx P
    have := F.low x (List.mem_filter.1 (List.mem_of_getLast? hx)).1
    rcases P with P | P
    · rw [P]; exact F.says f x hx
    · simp at P; omega
  rcases of_rows (sum := sum) (k := k+1) (l := l) (t := t) (f := f) n with ⟨a, _⟩ | a
  · rw [a] at hs; exact .inl (old (List.sublist_nil.1 hs))
  · rw [a] at hs
    by_cases u : of l f = []
    · simp only [u, ite_true, List.cons_append, List.nil_append, List.sublist_cons_iff, List.sublist_nil] at hs hx P
      rcases hs with (hs | ⟨r, hs, rfl⟩) | ⟨r, hs, rfl | ⟨r', rfl, rfl⟩⟩ <;> first | exact .inl (old hs) | skip
      all_goals (rw [hs] at hx P; simp at hx; subst hx; simp at P; first | exact .inl P | exact .inr P | exact P.symm)
    · simp only [u, ite_false, List.nil_append, List.sublist_cons_iff, List.sublist_nil] at hs
      rcases hs with hs | ⟨r, hs, rfl⟩
      · exact .inl (old hs)
      · rw [hs] at hx P; simp at hx; subst hx
        rw [List.dropLast_concat] at P
        cases g : (of l f).getLast? with
        | none => simp at g; exact absurd g u
        | some y => rw [g] at P; simp only [F.says f y g] at P; rcases P with P | P
                    · exact .inr P
                    · exact .inl P.2

/-- The old tree passes wherever the notes broke off (`p`: they arrive from the front); the new one passes once they are all there. -/
theorem passes {sum : C → S} {k t l p} {b : Batch C} {s : Option S} {f} (c : Bool) (F : Full sum k t l) (n : (b.map (·.1)).Nodup) (h : p <+: rows sum (k+1) l t b)
    (g : s = (t f).map sum ∨ p = rows sum (k+1) l t b ∧ s = (new t b f).map sum) : Pass c (l ++ p) f s := by
  intro x hx
  have old : of p f = [] → s = (t f).map sum → s = x.2.2 := by
    intro z e; rw [of_append, z, List.append_nil] at hx; rw [e, F.says f x hx]
  have la : of p f ≠ [] → (l ++ p).getLast?.map (·.1) = some (k+1) := by
    intro z; obtain ⟨r, hr⟩ : ∃ r, p.getLast? = some r := by cases g : p.getLast? with
      | none => simp at g; simp [g, of] at z
      | some r => exact ⟨r, rfl⟩
    rw [List.getLast?_append, hr]; simp [low_rows r (h.subset (List.mem_of_getLast? hr))]
  have hs : of p f <+: of (rows sum (k+1) l t b) f := h.filter _
  rcases of_rows (sum := sum) (k := k+1) (l := l) (t := t) (f := f) n with ⟨a, w⟩ | a
  · rw [a] at hs; have z := List.prefix_nil.1 hs
    refine .inl (old z ?_); rcases g with g | g
    · exact g
    · rw [g.2, w]
  · rcases List.prefix_concat_iff.1 (a ▸ hs) with z | z
    · have la := la (by rw [z]; simp)
      rw [of_append, z, ← List.append_assoc] at hx ⊢; simp only [List.getLast?_concat, Option.some.injEq] at hx; subst hx
      rcases g with g | g
      · refine .inr ⟨la, ?_⟩; rw [List.dropLast_concat, g]
        by_cases u : of l f = []
        · simp [u]
        · cases y : (of l f).getLast? with
          | none => simp at y; exact absurd y u
          | some y' => simp [u, y, F.says f y' y]
      · exact .inl g.2
    · have ne : p ≠ rows sum (k+1) l t b := by
        intro e; rw [e, a] at z; have := z.length_le; simp at this; omega
      have g : s = (t f).map sum := by rcases g with g | g
                                       · exact g
                                       · exact absurd g.1 ne
      by_cases u : of l f = []
      · simp only [u, ite_true] at z
        rcases List.prefix_cons_iff.1 z with z | ⟨r, z, q⟩
        · exact .inl (old z g)
        · rw [List.prefix_nil.1 q] at z; rw [of_append, z] at hx; simp at hx; subst hx; exact .inl g
      · simp only [u, ite_false] at z; exact .inl (old (List.prefix_nil.1 z) g)

/-! ### The three steps on the disk -/
def noteW (n : Nat) : List (Row S) → List (Write (Row S) C)
  | [] => []
  | r :: R => .note n (some r) :: noteW (n+1) R
def dataW (ino : Nat → Nat) (b : Batch C) : List (Write V C) := b.filterMap fun x => x.2.map (Write.data (ino x.1))
def nameW (ino : Nat → Nat) (b : Batch C) : List (Write V C) := b.map fun x => .name x.1 0 (x.2.map fun _ => ino x.1)
def done (d : Disk V C) (ws : List (Write V C)) : Disk V C := ws.foldl Write.go d
/-- `.new` is a new file: no name leads to it, and each file has its own. (A second name for the OLD contents, a hard link, does no harm.) -/
structure Fresh (d : Disk V C) (ino : Nat → Nat) (b : Batch C) : Prop where
  free : ∀ f p x, x ∈ b → d.name f p ≠ some (ino x.1)
  own : ∀ x ∈ b, ∀ y ∈ b, ino x.1 = ino y.1 → x.1 = y.1
/-- The disk `d` after `k` whole batches. -/
structure At (sum : C → S) (d : Disk (Row S) C) (k : Nat) (t : Tree C) (l : List (Row S)) : Prop where
  note : ∀ r, d.note r = l[r]?
  tree : ∀ f, see d f = t f
  full : Full sum k t l

/-- A cell shows what it was, or what one of the writes put there. -/
theorem note_from (d : Disk V C) (ws : List (Write V C)) (r) : ∀ n, (seen d ws n).note r = d.note r ∨ ∃ v, Write.note r v ∈ ws ∧ (seen d ws n).note r = v
  | 0 => .inl rfl
  | n+1 => by
    rw [seen_succ]; cases g : ws[n]? with
    | none => exact note_from d ws r n
    | some w => cases w with
      | note h v => by_cases y : r = h
                    · subst y; exact .inr ⟨v, List.mem_of_getElem? g, by simp [Write.go, put]⟩
                    · simpa [Write.go, put, y] using note_from d ws r n
      | name h p i => exact note_from d ws r n
      | data i c => exact note_from d ws r n
theorem name_from (d : Disk V C) (ws : List (Write V C)) (f p) : ∀ n, (seen d ws n).name f p = d.name f p ∨ ∃ i, Write.name f p i ∈ ws ∧ (seen d ws n).name f p = i
  | 0 => .inl rfl
  | n+1 => by
    rw [seen_succ]; cases g : ws[n]? with
    | none => exact name_from d ws f p n
    | some w => cases w with
      | name h q i => by_cases y : f = h ∧ p = q
                      · obtain ⟨rfl, rfl⟩ := y; exact .inr ⟨i, List.mem_of_getElem? g, by simp [Write.go, put]⟩
                      · have : (Write.go (seen d ws n) (.name h q i)).name f p = (seen d ws n).name f p := by
                          by_cases z : f = h
                          · subst z; simp [Write.go, put, show p ≠ q from fun u => y ⟨rfl, u⟩]
                          · simp [Write.go, put, z]
                        rw [this]; exact name_from d ws f p n
      | note h v => exact name_from d ws f p n
      | data i c => exact name_from d ws f p n
theorem data_same {d : Disk V C} {ws a b e} (A : After d ws 0 a b e) {i} (h : ∀ c, Write.data i c ∉ ws) : e.data i = d.data i :=
  A.data i fun _ c _ g => h c (List.mem_of_getElem? g)
theorem note_same {d : Disk V C} {ws a b e} (A : After d ws 0 a b e) {r} (h : ∀ v, Write.note r v ∉ ws) : e.note r = d.note r := by
  rcases A.note r with x | ⟨_, q, v, _, x⟩
  · rw [x]; rcases note_from d ws r (a r) with y | ⟨v, y, _⟩
    · exact y
    · exact absurd y (h v)
  · exact absurd (List.mem_of_getElem? x) (h v)
theorem name_of {d : Disk V C} {ws a b e} (A : After d ws 0 a b e) (f p) : e.name f p = d.name f p ∨ ∃ i, Write.name f p i ∈ ws ∧ e.name f p = i := by
  rw [A.name]; exact name_from ..
/-- What is there when a step is on disk is one of the states a cut in it may leave. -/
theorem after_done (d : Disk V C) (ws : List (Write V C)) : After d ws 0 (fun _ => ws.length) (fun _ _ => ws.length) (done d ws) := by
  have e : seen d ws ws.length = done d ws := by simp [seen, done]
  refine ⟨fun _ => by simp, fun _ => .inl (by rw [e]), fun _ _ => by rw [e], fun i h => ?_⟩
  have : ∀ (ws : List (Write V C)) (d : Disk V C), (∀ c, Write.data i c ∉ ws) → (done d ws).data i = d.data i := by
    intro ws; induction ws with
    | nil => intro d _; rfl
    | cons w ws ih =>
      intro d h; show (done (w.go d) ws).data i = _
      rw [ih _ fun c hc => h c (List.mem_cons_of_mem _ hc)]
      cases w with
      | data j c => have : i ≠ j := fun x => h c (by simp [x])
                    simp [Write.go, put, this]
      | _ => rfl
  exact this ws d fun c hc => by obtain ⟨q, hq⟩ := List.getElem?_of_mem hc; exact h q c (by omega) hq

theorem note_mem {R : List (Row S)} {r v} : ∀ {n}, (Write.note r v : Write (Row S) C) ∈ noteW n R → n ≤ r ∧ v = R[r-n]? := by
  induction R with
  | nil => intro n h; simp [noteW] at h
  | cons x R ih =>
    intro n h; simp only [noteW, List.mem_cons, Write.note.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · obtain ⟨a, b⟩ := ih h; refine ⟨by omega, ?_⟩; rw [b, show r - n = (r - (n+1)) + 1 by omega]; simp
theorem noteW_only {R : List (Row S)} {n} : ∀ w ∈ (noteW n R : List (Write (Row S) C)), ∃ r v, w = .note r v := by
  induction R generalizing n with
  | nil => intro w h; simp [noteW] at h
  | cons x R ih => intro w h; rcases List.mem_cons.1 h with h | h
                   · exact ⟨_, _, h⟩
                   · exact ih w h
theorem note_done (R : List (Row S)) : ∀ (l : List (Row S)) (d : Disk (Row S) C), (∀ r, d.note r = l[r]?) → ∀ r, (done d (noteW l.length R)).note r = (l ++ R)[r]? := by
  induction R with
  | nil => intro l d h r; simpa [noteW, done] using h r
  | cons x R ih =>
    intro l d h r
    have := ih (l ++ [x]) (Write.go d (.note l.length (some x))) (fun r => by
      by_cases y : r = l.length
      · subst y; simp [Write.go, put]
      · simp only [Write.go, put, y, ite_false, h]
        by_cases z : r < l.length
        · rw [List.getElem?_append_left z]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]) r
    simpa [noteW, done] using this
theorem new_mem {t : Tree C} {b : Batch C} (n : (b.map (·.1)).Nodup) {x} (h : x ∈ b) : new t b x.1 = x.2 := by
  induction b with
  | nil => simp at h
  | cons y b ih =>
    have n := List.nodup_cons.1 n
    rcases List.mem_cons.1 h with rfl | h
    · simp [new]
    · have : y.1 ≠ x.1 := fun e => n.1 (List.mem_map.2 ⟨x, h, e.symm⟩)
      simpa [new, this] using ih n.2 h
theorem new_out {t : Tree C} {b : Batch C} {f} (h : ∀ x ∈ b, x.1 ≠ f) : new t b f = t f := by
  have : b.find? (·.1 == f) = none := by simpa using h
  simp [new, this]
theorem data_done {ino : Nat → Nat} {b : Batch C} : ∀ {d : Disk V C}, (∀ x ∈ b, ∀ y ∈ b, ino x.1 = ino y.1 → x.1 = y.1) → (b.map (·.1)).Nodup →
    ∀ x ∈ b, ∀ c, x.2 = some c → (done d (dataW ino b)).data (ino x.1) = some c := by
  induction b with
  | nil => intro d _ _ x h; simp at h
  | cons y b ih =>
    intro d o n x h c e
    have n' := List.nodup_cons.1 n
    have o' := fun x hx y hy => o x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have step : ∃ d' : Disk V C, done d (dataW ino (y :: b)) = done d' (dataW ino b) ∧ (∀ c, y.2 = some c → d'.data (ino y.1) = some c) := by
      cases g : y.2 with
      | none => exact ⟨d, by simp [dataW, g], fun _ h => by simp at h⟩
      | some c' => exact ⟨Write.go d (.data (ino y.1) c'), by simp [dataW, g, done], fun c h => by simpa [Write.go, put] using h⟩
    obtain ⟨d', e1, e2⟩ := step; rw [e1]
    rcases List.mem_cons.1 h with rfl | h
    · rw [data_same (after_done d' _), e2 c e]
      intro c' hc; simp only [dataW, List.mem_filterMap, Option.map_eq_some_iff, Write.data.injEq] at hc
      obtain ⟨z, hz, _, _, i, _⟩ := hc
      exact n'.1 (List.mem_map.2 ⟨z, hz, o z (List.mem_cons_of_mem _ hz) x (List.mem_cons_self ..) i⟩)
    · exact ih o' n'.2 x h c e

section Steps
variable {sum : C → S} {d e : Disk (Row S) C} {k : Nat} {t : Tree C} {l : List (Row S)} {b : Batch C} {ino : Nat → Nat} {a : Nat → Nat} {β : Nat → Nat → Nat}
/-- Step 1, broken off or whole: every file is the old one. -/
theorem step_note (A : After d (noteW l.length (rows sum (k+1) l t b)) 0 a β e) : e.name = d.name ∧ e.data = d.data := by
  constructor
  · funext f p; rcases name_of A f p with x | ⟨i, x, _⟩
    · exact x
    · obtain ⟨_, _, h⟩ := noteW_only _ x; simp at h
  · funext i; refine data_same A fun c x => ?_; obtain ⟨_, _, h⟩ := noteW_only _ x; simp at h
/-- Step 2: the notes and the names stand. -/
theorem step_data (A : After d (dataW ino b) 0 a β e) : e.note = d.note ∧ e.name = d.name ∧ ∀ i, (∀ x ∈ b, i ≠ ino x.1) → e.data i = d.data i := by
  refine ⟨?_, ?_, fun i h => data_same A fun c x => ?_⟩
  · funext r; refine note_same A fun v x => ?_; simp [dataW] at x
  · funext f p; rcases name_of A f p with x | ⟨i, x, _⟩
    · exact x
    · simp [dataW] at x
  · simp only [dataW, List.mem_filterMap, Option.map_eq_some_iff, Write.data.injEq] at x
    obtain ⟨y, hy, _, _, z, _⟩ := x; exact h y hy z.symm
/-- Step 3: the notes and all contents stand, each name is the old one or the new one. -/
theorem step_name (A : After d (nameW ino b) 0 a β e) : e.note = d.note ∧ e.data = d.data ∧ ∀ f, e.name f 0 = d.name f 0 ∨ ∃ x ∈ b, x.1 = f ∧ e.name f 0 = x.2.map fun _ => ino f := by
  refine ⟨?_, ?_, fun f => ?_⟩
  · funext r; refine note_same A fun v x => ?_; simp [nameW] at x
  · funext i; refine data_same A fun c x => ?_; simp [nameW] at x
  · rcases name_of A f 0 with x | ⟨i, x, y⟩
    · exact .inl x
    · simp only [nameW, List.mem_map, Write.name.injEq] at x
      obtain ⟨z, hz, rfl, _, rfl⟩ := x; exact .inr ⟨z, hz, rfl, y⟩

/-- `After d ws 0` holds every moment of the step: a cut after its first `n` writes leaves nothing else. -/
theorem any_moment {d e : Disk V C} {ws n} (A : After d (ws.take n) 0 a β e) : After d ws 0 (fun h => min (a h) n) (fun h p => min (β h p) n) e := by
  have s : ∀ m, seen d (ws.take n) m = seen d ws (min m n) := fun m => by simp [seen, List.take_take]
  have g : ∀ (q : Nat) (w : Write V C), (ws.take n)[q]? = some w → ws[q]? = some w := by
    intro q w h; rw [List.getElem?_take] at h; split at h
    · exact h
    · simp at h
  refine ⟨fun _ => by simp, fun h => ?_, fun h p => by rw [← s]; exact A.name h p, fun i h => A.data i fun q c z x => h q c z (g _ _ x)⟩
  rcases A.note h with x | ⟨x, q, v, y, z⟩
  · exact .inl (by rw [← s]; exact x)
  · exact .inr ⟨x, q, v, y, g _ _ z⟩
/-- Between two batches everything passes: so too when a cut falls into `begin`, which replaces `written.tsv` by a rename: the old one or the new one, both true. -/
theorem between (D : At sum d k t l) : ∀ c f, Pass c l f ((see d f).map sum) := fun _ f x h => .inl (by rw [D.tree, D.full.says f x h])

abbrev disk1 (sum : C → S) (d : Disk (Row S) C) (k t l) (b : Batch C) := done d (noteW l.length (rows sum (k+1) l t b))
abbrev disk2 (sum : C → S) (d : Disk (Row S) C) (k t l) (b : Batch C) (ino : Nat → Nat) := done (disk1 sum d k t l b) (dataW ino b)
abbrev disk3 (sum : C → S) (d : Disk (Row S) C) (k t l) (b : Batch C) (ino : Nat → Nat) := done (disk2 sum d k t l b ino) (nameW ino b)
/-- After step 1, 2: the notes are those of the whole batch, the tree is the old one, the new contents lie beside it. -/
theorem at2 (D : At sum d k t l) (R : Fresh d ino b) (A : After (disk1 sum d k t l b) (dataW ino b) 0 a β e) :
    (∀ r, e.note r = (l ++ rows sum (k+1) l t b)[r]?) ∧ ∀ f, see e f = t f := by
  obtain ⟨n1, d1⟩ := step_note (after_done d _); obtain ⟨x, y, z⟩ := step_data A
  refine ⟨fun r => by rw [x]; exact note_done _ l d D.note r, fun f => ?_⟩
  rw [← D.tree f]; unfold see; rw [y, n1]
  cases g : d.name f 0 with
  | none => rfl
  | some i => show e.data i = d.data i; rw [z i fun x hx q => R.free f 0 x hx (q ▸ g), d1]
theorem see3 (D : At sum d k t l) (n : (b.map (·.1)).Nodup) (R : Fresh d ino b) (A : After (disk2 sum d k t l b ino) (nameW ino b) 0 a β e) :
    (∀ r, e.note r = (l ++ rows sum (k+1) l t b)[r]?) ∧ ∀ f, see e f = t f ∨ see e f = new t b f := by
  obtain ⟨x, y⟩ := at2 D R (after_done _ _); obtain ⟨u, v, w⟩ := step_name A
  refine ⟨fun r => by rw [u]; exact x r, fun f => ?_⟩
  rcases w f with w | ⟨z, hz, rfl, w⟩
  · left; rw [← y f]; unfold see; rw [w, v]
  · right; rw [new_mem n hz]; unfold see; rw [w, v]
    cases g : z.2 with
    | none => rfl
    | some c => exact data_done R.own n z hz c g

/-- **A cut at any moment of a batch** (`A`: in which step). `m`: the notes arrive from the front (a file has ONE length). Then every file is the old one or the new one, whole; and at
the next start everything passes: with a disk that keeps its word nothing is named, so what IS named was damaged by something else. -/
theorem cut_right (D : At sum d k t l) (n : (b.map (·.1)).Nodup) (R : Fresh d ino b)
    (A : After d (noteW l.length (rows sum (k+1) l t b)) 0 a β e ∧ (∃ m, ∀ r, (e.note r).isSome ↔ r < m) ∨ After (disk1 sum d k t l b) (dataW ino b) 0 a β e ∨
      After (disk2 sum d k t l b ino) (nameW ino b) 0 a β e) :
    (∀ f, see e f = t f ∨ see e f = new t b f) ∧ ∃ p, p <+: rows sum (k+1) l t b ∧ (∀ r, e.note r = (l ++ p)[r]?) ∧ ∀ c f, Pass c (l ++ p) f ((see e f).map sum) := by
  rcases A with ⟨A, m, hm⟩ | A | A
  · obtain ⟨x, y⟩ := step_note A
    have tr : ∀ f, see e f = t f := fun f => by rw [← D.tree f]; unfold see; rw [x, y]
    refine ⟨fun f => .inl (tr f), (rows sum (k+1) l t b).take (m - l.length), List.take_prefix _ _, fun r => ?_, fun c f => passes c D.full n (List.take_prefix _ _) (.inl (by rw [tr]))⟩
    by_cases i : r < l.length
    · rw [note_same A fun v q => by have := (note_mem q).1; omega, D.note, List.getElem?_append_left i]
    · have cell : e.note r = none ∨ e.note r = (rows sum (k+1) l t b)[r - l.length]? := by
        rcases A.note r with z | z
        · rcases note_from d _ r (a r) with q | ⟨v, q, s⟩
          · left; rw [z, q, D.note, List.getElem?_eq_none (by omega)]
          · right; rw [z, s, (note_mem q).2]
        · exact .inl z.1
      rw [List.getElem?_append_right (by omega), List.getElem?_take]
      have := hm r
      rcases cell with z | z
      · rw [z] at this ⊢; simp at this; rw [ite_eq_right (by omega)]
      · rw [z] at this ⊢; split
        · rfl
        · cases g : (rows sum (k+1) l t b)[r - l.length]? with
          | none => rfl
          | some x => rw [g] at this; simp at this; omega
  · obtain ⟨x, y⟩ := at2 D R A
    exact ⟨fun f => .inl (y f), _, List.prefix_refl _, x, fun c f => passes c D.full n (List.prefix_refl _) (.inl (by rw [y]))⟩
  · obtain ⟨x, y⟩ := see3 D n R A
    refine ⟨y, _, List.prefix_refl _, x, fun c f => passes c D.full n (List.prefix_refl _) ?_⟩
    rcases y f with y | y
    · exact .inl (by rw [y])
    · exact .inr ⟨rfl, by rw [y]⟩

theorem name_done : ∀ {b : Batch C} {d : Disk V C}, (b.map (·.1)).Nodup → ∀ x ∈ b, (done d (nameW ino b)).name x.1 0 = x.2.map fun _ => ino x.1
  | [], _, _, _, h => by simp at h
  | y :: b, d, n, x, h => by
    have n' := List.nodup_cons.1 n
    show (done (Write.go d (.name y.1 0 (y.2.map fun _ => ino y.1))) (nameW ino b)).name x.1 0 = _
    rcases List.mem_cons.1 h with rfl | h
    · rcases name_of (after_done _ (nameW ino b)) x.1 0 with q | ⟨i, q, _⟩
      · rw [q]; simp [Write.go, put]
      · simp only [nameW, List.mem_map, Write.name.injEq] at q
        obtain ⟨z, hz, e, _⟩ := q; exact absurd (List.mem_map.2 ⟨z, hz, e⟩) n'.1
    · exact name_done n'.2 x h

/-- **The whole batch**: every file is the new one, and the next batch starts from there. -/
theorem batch_done (D : At sum d k t l) (n : (b.map (·.1)).Nodup) (R : Fresh d ino b) :
    At sum (disk3 sum d k t l b ino) (k+1) (new t b) (l ++ rows sum (k+1) l t b) := by
  have A := after_done (disk2 sum d k t l b ino) (nameW ino b)
  obtain ⟨x, y⟩ := see3 D n R A
  refine ⟨x, fun f => ?_, full_next D.full n⟩
  by_cases h : ∃ z ∈ b, z.1 = f
  · obtain ⟨z, hz, rfl⟩ := h
    rw [new_mem n hz]; unfold see; rw [name_done n z hz, (step_name A).2.1]
    cases g : z.2 with
    | none => rfl
    | some c => exact data_done R.own n z hz c g
  · have o : new t b f = t f := new_out fun z hz e => h ⟨z, hz, e⟩
    rcases y f with y | y
    · rw [y, o]
    · exact y
end Steps

/-- From a start on, batch after batch. `h`: all trees until now, the newest first. The start (`begin`) writes one true row for each file it knows, whatever tree a cut has left: so
all of this holds for any number of cuts. -/
inductive Runs (sum : C → S) : Disk (Row S) C → Nat → Tree C → List (Row S) → List (Tree C) → Prop
  | start {d t l} (note : ∀ r, d.note r = l[r]?) (tree : ∀ f, see d f = t f) (true_ : ∀ r ∈ l, r.1 = 0 ∧ r.2.2 = (t r.2.1).map sum) : Runs sum d 0 t l [t]
  | batch {d k t l h b ino} (before : Runs sum d k t l h) (n : (b.map (·.1)).Nodup) (R : Fresh d ino b) :
      Runs sum (disk3 sum d k t l b ino) (k+1) (new t b) (l ++ rows sum (k+1) l t b) (new t b :: h)
theorem of_mem {l : List (Row S)} {f x} (h : (of l f).getLast? = some x) : x ∈ l ∧ x.2.1 = f := by
  have := List.mem_filter.1 (List.mem_of_getLast? h); exact ⟨this.1, by simpa using this.2⟩
/-- `cut_right` holds in every batch of every run. -/
theorem runs_at {sum : C → S} {d k t l h} (r : Runs sum d k t l h) : At sum d k t l := by
  induction r with
  | start note tree tr => exact ⟨note, tree, fun r h => by simp [tr r h], fun f x h => by have := of_mem h; rw [(tr x this.1).2, this.2]⟩
  | batch _ n R ih => exact batch_done ih n R

/-! ### A disk that forgets forced writes, damages files, or files changed by somebody else: ANY disk `e` -/

/-- The notes that can be read: some of a start, or all of some batches and some of the next. (A hole before the last batch: `look` names `written.tsv`.) `t`, `t'`: the trees they
speak of, before and after that batch. -/
inductive Left (sum : C → S) : Tree C → Tree C → List (Row S) → Prop
  | start {t p} (tr : ∀ r ∈ p, r.1 = 0 ∧ r.2.2 = (t r.2.1).map sum) : Left sum t t p
  | batch {k t l b p} (F : Full sum k t l) (n : (b.map (·.1)).Nodup) (h : p.Sublist (rows sum (k+1) l t b)) (q : p ≠ []) : Left sum t (new t b) (l ++ p)

/-- **Whatever the disk forgot**: if the notes are still the front of what was written, they speak of two trees of this run, one after the other. Which ones: not known. -/
theorem runs_left {sum : C → S} {d k t l h} (r : Runs sum d k t l h) : ∀ {q}, q <+: l → ∃ t0 t1 i, Left sum t0 t1 q ∧ h[i]? = some t1 ∧ (t0 = t1 ∨ h[i+1]? = some t0) := by
  induction r with
  | @start _ t _ _ _ tr => intro q hq; exact ⟨t, t, 0, .start fun r h => tr r (hq.subset h), rfl, .inl rfl⟩
  | @batch d k t l h b ino before n R ih =>
    intro q hq
    have older : q <+: l → ∃ t0 t1 i, Left sum t0 t1 q ∧ (new t b :: h)[i]? = some t1 ∧ (t0 = t1 ∨ (new t b :: h)[i+1]? = some t0) := by
      intro x; obtain ⟨t0, t1, i, y, z, w⟩ := ih x; exact ⟨t0, t1, i+1, y, by simpa using z, by simpa using w⟩
    rcases List.prefix_or_prefix_of_prefix hq (List.prefix_append l _) with x | ⟨p, rfl⟩
    · exact older x
    · by_cases e : p = []
      · exact older (by simp [e])
      · refine ⟨t, new t b, 0, .batch (runs_at before).full n ((List.prefix_append_right_inj l).1 hq).sublist e, rfl, .inr ?_⟩
        cases before <;> rfl

/-- **Old, new or named, on ANY disk**: a file the notes know and that passes is the one of these two trees, whole (`u`: what is there has the sum of a right text only
if it is that text; `true`: see `gone_silent`). Not said: that it is the LAST tree; that a file unknown to the notes is right (`unknown_silent`). -/
theorem old_new_or_named {sum : C → S} {t0 t1 q} (L : Left sum t0 t1 q) (e : Disk V C) {f}
    (u : ∀ a b, see e f = some a → t0 f = some b ∨ t1 f = some b → sum a = sum b → a = b) (kn : of q f ≠ [])
    (P : Pass true q f ((see e f).map sum)) : see e f = t0 f ∨ see e f = t1 f := by
  have inj : ∀ {o : Option C}, (o = t0 f ∨ o = t1 f) → (see e f).map sum = o.map sum → see e f = o := by
    intro o w h; cases g : see e f <;> cases o <;> simp_all
    exact u _ _ rfl (w.imp Eq.symm Eq.symm) h
  cases L with
  | start tr =>
    left; apply inj (.inl rfl)
    obtain ⟨x, hx⟩ : ∃ x, (of q f).getLast? = some x := by cases g : (of q f).getLast? with
      | none => simp at g; exact absurd g kn
      | some x => exact ⟨x, rfl⟩
    have m := of_mem hx
    rcases P x hx with P | ⟨_, P⟩
    · rw [P, (tr x m.1).2, m.2]
    · rw [P]; cases g : (of q f).dropLast.getLast? with
      | none => simp [(tr x m.1).2, m.2]
      | some y => have := List.mem_filter.1 (List.dropLast_subset _ (List.mem_of_getLast? g))
                  simp only [(tr y this.1).2]; rw [show y.2.1 = f by simpa using this.2]
  | batch F n h z => exact (broken_off F n h z kn P).imp (inj (.inl rfl)) (inj (.inr rfl))

/-- **What is made from a damaged file does not go on silently**: `begin` goes on only if every file of `root` passes. Then whatever is made (`g`) from files of `root` alone is what
it is after a stop in that batch (`T`), without a cut. For all other files the damage is only said. -/
theorem goes_on {sum : C → S} {t0 t1 q} (L : Left sum t0 t1 q) (e : Disk V C) (root : Nat → Prop)
    (u : ∀ f a b, see e f = some a → t0 f = some b ∨ t1 f = some b → sum a = sum b → a = b)
    (ok : ∀ f, root f → of q f ≠ [] ∧ Pass true q f ((see e f).map sum)) :
    ∃ T : Tree C, (∀ f, T f = t0 f ∨ T f = t1 f) ∧ ∀ {A : Type} (g : Tree C → A), (∀ x y : Tree C, (∀ f, root f → x f = y f) → g x = g y) → g (see e) = g T := by
  classical
  refine ⟨fun f => if root f then see e f else t0 f, fun f => ?_, fun g hg => hg _ _ fun f r => by simp [r]⟩
  by_cases r : root f
  · simp only [r, ite_true]; exact old_new_or_named L e (u f) (ok f r).1 (ok f r).2
  · simp [r]

/-! ### Each property is needed. File 0 holds 1 and gets 2; contents are their own sums -/
def was : Disk (Row Nat) Nat := ⟨fun r => if r = 0 then some (0, 0, some 1) else none, fun f p => if f = 0 ∧ p = 0 then some 0 else none, fun i => if i = 0 then some 1 else none⟩
def said : List (Row Nat) := [(0, 0, some 1)]
theorem was_at : At id was 0 (see was) said :=
  ⟨fun r => by cases r <;> simp [was, said], fun _ => rfl, fun r h => by simp_all [said], fun f x h => by
    obtain ⟨m, rfl⟩ := of_mem h; simp only [said, List.mem_singleton] at m; subst m; rfl⟩
def torn_ (d : Disk V Nat) (i : Nat) : Disk V Nat := { d with data := put d.data i (some 77) }
/-- What a cut may leave: all writes arrived, but the contents of inode `i`, not forced, are damaged. -/
theorem after_torn (d : Disk V Nat) (ws) (i c : Nat) (h : Write.data i c ∈ ws) : After d ws 0 (fun _ => ws.length) (fun _ _ => ws.length) (torn_ (done d ws) i) := by
  have D := after_done d ws
  refine ⟨D.late, D.note, D.name, fun j g => ?_⟩
  have : j ≠ i := fun e => by obtain ⟨q, hq⟩ := List.getElem?_of_mem h; exact g q c (by omega) (e ▸ hq)
  rw [← D.data j g]; simp [torn_, put, this]

/-- **Contents forced before the rename**: else the name leads to damage. It is named. -/
theorem force_contents : ∃ a β e, After (disk1 id was 0 (see was) said [(0, some 2)]) (dataW (fun _ => 1) [(0, some 2)] ++ nameW (fun _ => 1) [(0, some 2)]) 0 a β e ∧
    see e 0 = some 77 ∧ ∀ c, ¬ Pass c (said ++ rows id 1 said (see was) [(0, some 2)]) 0 (see e 0) := by
  refine ⟨_, _, _, after_torn _ _ 1 2 (by simp [dataW]), rfl, fun c P => ?_⟩
  have := P (1, 0, some 2) rfl; revert this; cases c <;> decide
/-- **Notes forced before the rename**: else the new file is there and its note is not: whole, but named. -/
theorem force_notes : ∃ a β e, After was (noteW 1 [(1, 0, some 2)] ++ dataW (fun _ => 1) [(0, some 2)] ++ nameW (fun _ => 1) [(0, some 2)]) 0 a β e ∧
    (∀ r, e.note r = said[r]?) ∧ see e 0 = some 2 ∧ ∀ c, ¬ Pass c said 0 (see e 0) := by
  have D := after_done was (noteW 1 [(1, 0, some 2)] ++ dataW (fun _ => 1) [(0, some 2)] ++ nameW (fun _ => 1) [(0, some 2)])
  refine ⟨fun _ => 0, _, { done was (noteW 1 [(1, 0, some 2)] ++ dataW (fun _ => 1) [(0, some 2)] ++ nameW (fun _ => 1) [(0, some 2)]) with note := was.note }, ⟨fun h => ⟨by simp, (D.late h).2⟩, fun _ => .inl rfl, D.name, D.data⟩, was_at.note, rfl, fun c P => ?_⟩
  have := P (0, 0, some 1) rfl; revert this; cases c <;> decide
/-- **The folder forced before the next batch**: else the notes of batch 2 (file 1) are there and the rename of batch 1 is not: file 0 is whole, two batches old, and named. -/
theorem force_folder : ∃ a β e, After (disk2 id was 0 (see was) said [(0, some 2)] (fun _ => 1)) (nameW (fun _ => 1) [(0, some 2)] ++ noteW 2 [(2, 1, none), (2, 1, some 5)]) 0 a β e ∧
    (∀ r, r < 4 → e.note r = (said ++ [(1, 0, some 2), (2, 1, none), (2, 1, some 5)])[r]?) ∧ see e 0 = some 1 ∧
    ∀ c, ¬ Pass c (said ++ [(1, 0, some 2), (2, 1, none), (2, 1, some 5)]) 0 (see e 0) := by
  have D := after_done (disk2 id was 0 (see was) said [(0, some 2)] (fun _ => 1)) (nameW (fun _ => 1) [(0, some 2)] ++ noteW 2 [(2, 1, none), (2, 1, some 5)])
  refine ⟨_, fun _ _ => 0, { done (disk2 id was 0 (see was) said [(0, some 2)] (fun _ => 1)) (nameW (fun _ => 1) [(0, some 2)] ++ noteW 2 [(2, 1, none), (2, 1, some 5)]) with name := was.name }, ⟨fun h => ⟨(D.late h).1, by simp⟩, D.note, fun _ _ => rfl, D.data⟩, ?_, rfl, fun c P => ?_⟩
  · intro r h; match r with
    | 0 | 1 | 2 | 3 => rfl
    | n+4 => omega
  · have := P (1, 0, some 2) rfl; revert this; cases c <;> decide
/-- **The notes arrive from the front**: with a hole (file 3 is new to them; the row of what is there is lost, that of what is to come is not) the untouched file is named. -/
theorem front_needed : [(1, 3, some 6)].Sublist (rows id 1 said (fun _ => some 4) [(3, some 6)]) ∧ ∀ c, ¬ Pass c (said ++ [(1, 3, some 6)]) 3 (some 4) :=
  ⟨by decide, fun c P => by have := P (1, 3, some 6) rfl; revert this; cases c <;> decide⟩
/-- **A sum that tells contents apart**: else damage passes. -/
theorem sums_needed : Pass true [(0, 0, some 0)] 0 ((some 77).map fun _ : Nat => 0) := fun x h => .inl (by simp [of] at h; subst h; rfl)
/-- **A file is named once in a batch**: twice (2, then 3), and the untouched file is named after a cut. -/
theorem once_needed : ∀ c, ¬ Pass c (said ++ rows id 1 said (see was) [(0, some 2), (0, some 3)]) 0 (some 1) := fun c P => by
  have := P (1, 0, some 3) rfl; revert this; cases c <;> decide
/-- **HOLE in the program as it is** (`false`): right after a start all rows are of batch 0 and have no row before them; then a file that is GONE passes. With the cure it does not. -/
theorem gone_silent : Pass false said 0 (none : Option Nat) ∧ ¬ Pass true said 0 (none : Option Nat) :=
  ⟨fun x h => by simp [of, said] at h; subst h; exact .inr ⟨rfl, rfl⟩, fun P => by have := P (0, 0, some 1) rfl; revert this; decide⟩
/-- **A file the notes do not know is not looked at**: were the notes lost that name it first, any damage passes. -/
theorem unknown_silent : ∀ c s, Pass c said 5 s := fun c s x h => by simp [of, said] at h
end Store
end Cut
