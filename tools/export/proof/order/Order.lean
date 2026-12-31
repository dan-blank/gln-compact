/- A checker for the finished numbering of the order (`change/order`), and what a yes means. 31 Dec 2026 (Claude Opus 5.6). Nothing is imported.
Places are 0 .. n-1; place 0 is "outside" and needs the main theorems; an edge `u → y` says `u` needs `y`. Nothing is assumed about how the numbers were made. -/
namespace Struct

/-! ## 1. What is meant -/
section
variable (E : Nat → Nat → Prop)
/-- Reached from the outside when all that `gone` holds of is taken out. -/
inductive Reach (gone : Nat → Prop) : Nat → Prop
  | top : ¬ gone 0 → Reach gone 0
  | step {u y} : Reach gone u → E u y → ¬ gone y → Reach gone y
def Live (y : Nat) : Prop := Reach E (fun _ => False) y
/-- What falls with the places in `gone` (themselves included). -/
def Falls (gone : Nat → Prop) (y : Nat) : Prop := Live E y ∧ ¬ Reach E gone y
/-- A way along the edges. -/
inductive Way : Nat → Nat → List Nat → Prop
  | nil (x) : Way x x [x]
  | snoc {x u y l} : Way x u l → E u y → Way x y (y :: l)
/-- `x` dominates `y`: every way from the outside to `y` passes `x`. -/
def Dom (x y : Nat) : Prop := Live E y ∧ ∀ l, Way E 0 y l → x ∈ l
end

variable {E : Nat → Nat → Prop}
theorem reach_iff_way {gone : Nat → Prop} {y} : Reach E gone y ↔ ∃ l, Way E 0 y l ∧ ∀ z ∈ l, ¬ gone z := by
  constructor
  · intro r; induction r with
    | top h => exact ⟨_, .nil 0, by simpa using h⟩
    | step _ e h ih => obtain ⟨l, w, hl⟩ := ih; exact ⟨_, w.snoc e, by simpa using ⟨h, hl⟩⟩
  · rintro ⟨l, w, hl⟩
    generalize h0 : 0 = z at w
    induction w with
    | nil => subst h0; exact .top (hl _ (by simp))
    | snoc _ e ih => exact .step (ih fun z hz => hl z (List.mem_cons_of_mem _ hz)) e (hl _ (by simp))
/-- **(1a) In any graph: what falls with `x` alone is what `x` dominates.** -/
theorem falls_iff_dom {x y} : Falls E (· = x) y ↔ Dom E x y := by
  unfold Falls Dom; rw [reach_iff_way]
  constructor
  · rintro ⟨h, n⟩; exact ⟨h, fun l w => Classical.byContradiction fun hx => n ⟨l, w, fun z hz e => hx (e ▸ hz)⟩⟩
  · rintro ⟨h, n⟩; exact ⟨h, fun ⟨l, w, hl⟩ => hl x (n l w) rfl⟩

/-! ## 2. The checker -/
/-- A finished numbering, as the program writes it. `up`, `a`, `b` are help for the checker; nobody has to trust them. -/
structure Table where
  n : Nat
  start : Nat → Nat   -- edges of `u`: start u ≤ k < start (u+1)
  tgt : Nat → Nat
  stop : Nat → Nat    -- the stretch of `x` is [x, stop x)
  weight : Nat → Nat
  sum : Nat → Nat
  up : Nat → Nat      -- the next stretch around `y` begins here
  src : Nat → Nat     -- source of edge k
  a : Nat → Nat       -- two edges into `y`
  b : Nat → Nat
namespace Table
variable (t : Table)
def Edge (u y : Nat) : Prop := u < t.n ∧ ∃ k, t.start u ≤ k ∧ k < t.start (u + 1) ∧ t.tgt k = y
/-- Upwards from `b` to the first place not behind `a`. -/
def climb (up : Nat → Nat) (b a : Nat) : Nat := if b ≤ a then b else if _h : up b < b then climb up (up b) a else b
termination_by b
/-- Upwards from `b` to the first stretch that still holds `y`. -/
def around (up stop : Nat → Nat) (b y : Nat) : Nat := if y < stop b then b else if _h : up b < b then around up stop (up b) y else b
termination_by b
def below : Nat → (Nat → Bool) → Bool | 0, _ => true | k + 1, p => p k && below k p
def between (s : Nat) : Nat → (Nat → Bool) → Bool | 0, _ => true | k + 1, p => p (s + k) && between s k p
/-- Edge `k` is an edge into `y`. -/
def into (y k : Nat) : Bool := t.src k < t.n && t.start (t.src k) ≤ k && k < t.start (t.src k + 1) && t.tgt k = y
def okEdges (u : Nat) : Bool := between (t.start u) (t.start (u + 1) - t.start u) fun k => u < t.tgt k && t.tgt k < t.n && t.up (t.tgt k) ≤ u
def okPlace (y : Nat) : Bool :=
  y < t.stop y && t.stop y ≤ t.n && t.sum (y + 1) = t.sum y + t.weight y &&
  (y = 0 || t.up y < y && t.stop y ≤ t.stop (t.up y) && around t.up t.stop (y - 1) y = t.up y &&
    t.into y (t.a y) && t.into y (t.b y) && climb t.up (t.src (t.b y)) (t.src (t.a y)) = t.up y)
/-- **The checker.** One look at each edge, and steps upwards. -/
def check : Bool := below t.n fun y => t.okPlace y && t.okEdges y
end Table
open Table

theorem below_iff {n p} : below n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [below]
  | succ k ih => simp only [below, Bool.and_eq_true, ih]; exact ⟨fun h i hi => if e : i = k then e ▸ h.1 else h.2 i (by omega), fun h => ⟨h k (by omega), fun i hi => h i (by omega)⟩⟩
theorem between_iff {s n p} : between s n p = true ↔ ∀ k, s ≤ k → k < s + n → p k = true := by
  induction n with
  | zero => simp only [between, true_iff]; intro k _ _; omega
  | succ m ih => simp only [between, Bool.and_eq_true, ih]; exact ⟨fun h i h1 hi => if e : i = s + m then e ▸ h.1 else h.2 i h1 (by omega), fun h => ⟨h _ (by omega) (by omega), fun i h1 hi => h i h1 (by omega)⟩⟩

/-- What the checker has seen, in words of the graph alone. -/
structure Good (n : Nat) (E : Nat → Nat → Prop) (stop up : Nat → Nat) : Prop where
  edge {u y} : E u y → u < y ∧ y < n ∧ up y ≤ u
  self {y} : y < n → y < stop y ∧ stop y ≤ n
  tree {y} : 0 < y → y < n → up y < y ∧ stop y ≤ stop (up y) ∧ around up stop (y - 1) y = up y
  two {y} : 0 < y → y < n → ∃ a b, E a y ∧ E b y ∧ climb up b a = up y

theorem good_of_check {t : Table} (h : t.check = true) : Good t.n t.Edge t.stop t.up ∧ ∀ y < t.n, t.sum (y + 1) = t.sum y + t.weight y := by
  have h := below_iff.1 h
  have hp : ∀ y < t.n, t.okPlace y = true := fun y hy => by have := h y hy; simp only [Bool.and_eq_true] at this; exact this.1
  have he : ∀ y < t.n, t.okEdges y = true := fun y hy => by have := h y hy; simp only [Bool.and_eq_true] at this; exact this.2
  have hin : ∀ y k, t.into y k = true → t.Edge (t.src k) y := fun y k hk => by
    simp only [Table.into, Bool.and_eq_true, decide_eq_true_eq] at hk; exact ⟨hk.1.1.1, k, hk.1.1.2, hk.1.2, hk.2⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro u y ⟨hu, k, h1, h2, rfl⟩
    have := between_iff.1 (he u hu) k h1 (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨this.1.1, this.1.2, this.2⟩
  · intro y hy; have := hp y hy; simp only [okPlace, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
  · intro y h0 hy; have := hp y hy; simp only [okPlace, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h | h; · omega
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩
  · intro y h0 hy; have := hp y hy; simp only [okPlace, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h | h; · omega
    exact ⟨_, _, hin _ _ h.1.1.2, hin _ _ h.1.2, h.2⟩
  · intro y hy; have := hp y hy; simp only [okPlace, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2

/-! ## 3. Stretches are branches of the tree -/
/-- `x` is `y` or above it. -/
inductive Anc (up : Nat → Nat) (x : Nat) : Nat → Prop
  | refl : Anc up x x
  | up {y} : 0 < y → Anc up x (up y) → Anc up x y
section
variable {n : Nat} {stop up : Nat → Nat}
theorem anc_climb {x a : Nat} (hx : x ≤ a) : ∀ b, Anc up x b → Anc up x (climb up b a) := by
  intro b; induction b using Nat.strongRecOn with
  | ind b ih => intro h; unfold climb; split; · exact h
                split
                · rename_i h1 h2; cases h with
                  | refl => omega
                  | up _ h => exact ih _ h2 h
                · exact h
theorem anc_around {x y : Nat} (hx : y < stop x) : ∀ b, Anc up x b → Anc up x (around up stop b y) := by
  intro b; induction b using Nat.strongRecOn with
  | ind b ih => intro h; unfold around; split; · exact h
                split
                · rename_i h1 h2; cases h with
                  | refl => omega
                  | up _ h => exact ih _ h2 h
                · exact h
variable (g : Good n E stop up)
include g
theorem anc_stop {x y} (h : Anc up x y) (hy : y < n) : x ≤ y ∧ stop y ≤ stop x := by
  induction h with
  | refl => omega
  | up h0 _ ih => have := g.tree h0 hy; have := ih (by omega); omega
/-- **A stretch is a branch:** `y` stands in the stretch of `x` exactly if `x` is `y` or above it. -/
theorem anc_iff {x} : ∀ y, y < n → (Anc up x y ↔ x ≤ y ∧ y < stop x) := by
  intro y hy
  constructor
  · intro h; have := anc_stop g h hy; have := g.self hy; omega
  · induction y using Nat.strongRecOn with
    | ind y ih =>
      rintro ⟨h1, h2⟩
      by_cases e : x = y; · exact e ▸ .refl
      have := ih (y - 1) (by omega) (by omega) ⟨by omega, by omega⟩
      have := anc_around h2 _ this
      rw [(g.tree (by omega) hy).2.2] at this
      exact .up (by omega) this

theorem live {y} (hy : y < n) : Live E y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h0 : y = 0; · subst h0; exact .top id
    obtain ⟨a, _, ha, _⟩ := g.two (by omega) hy
    have := g.edge ha; exact .step (ih a (by omega) (by omega)) ha id
theorem reach_iff {x y} (h0 : 0 < x) (hy : y < n) : Reach E (· = x) y ↔ ¬ (x ≤ y ∧ y < stop x) := by
  rw [← anc_iff g y hy]
  constructor
  · intro r; induction r with
    | top => intro h; have := (anc_stop g h hy).1; omega
    | @step u y _ e hne ih =>
      have he := g.edge e
      have := ih (by omega); intro h
      cases h with
      | refl => exact hne rfl
      | up hp h =>
        have h1 := (anc_iff g _ (by omega)).1 h
        have h2 := (anc_iff g y hy).1 (.up hp h)
        exact this ((anc_iff g u (by omega)).2 ⟨by omega, by omega⟩)
  · induction y using Nat.strongRecOn with
    | ind y ih =>
      intro h
      by_cases hz : y = 0; · subst hz; exact .top (by omega)
      have hne : ¬ y = x := fun e => h (e ▸ .refl)
      obtain ⟨a, b, ha, hb, hc⟩ := g.two (by omega) hy
      have ea := g.edge ha; have eb := g.edge hb
      by_cases aa : Anc up x a
      · by_cases ab : Anc up x b
        · have := anc_climb ((anc_iff g a (by omega)).1 aa).1 b ab
          rw [hc] at this; exact absurd (.up (by omega) this) h
        · exact .step (ih b (by omega) (by omega) ab) hb hne
      · exact .step (ih a (by omega) (by omega) aa) ha hne
end

/-! ## 4. What a yes means -/
/-- The lines of all places for which `p` says yes. -/
def lines (w : Nat → Nat) (p : Nat → Bool) (n : Nat) : Nat := (((List.range n).filter p).map w).sum
theorem lines_stretch {w sum : Nat → Nat} {n} (h : ∀ y < n, sum (y + 1) = sum y + w y) {a b} (hab : a ≤ b) (hb : b ≤ n) :
    sum a + lines w (fun y => decide (a ≤ y ∧ y < b)) n = sum b := by
  have key : ∀ m ≤ n, lines w (fun y => decide (a ≤ y ∧ y < b)) m + sum (min a m) = sum (min b m) := by
    intro m; induction m with
    | zero => intro _; simp [lines]
    | succ m ih =>
      intro hm; have := ih (by omega); have hs := h m (by omega)
      have e : lines w (fun y => decide (a ≤ y ∧ y < b)) (m + 1) = lines w (fun y => decide (a ≤ y ∧ y < b)) m + if a ≤ m ∧ m < b then w m else 0 := by
        simp only [lines, List.range_succ, List.filter_append, List.map_append, List.sum_append]
        by_cases c : a ≤ m ∧ m < b <;> simp [c]
      rw [e]
      by_cases c1 : a ≤ m
      · by_cases c2 : m < b
        · rw [ite_eq_left ⟨c1, c2⟩, Nat.min_eq_left (by omega : a ≤ m + 1), Nat.min_eq_right (by omega : m + 1 ≤ b)]
          rw [Nat.min_eq_left c1, Nat.min_eq_right (by omega : m ≤ b)] at this; omega
        · rw [ite_eq_right (by omega), Nat.min_eq_left (by omega : a ≤ m + 1), Nat.min_eq_left (by omega : b ≤ m + 1)]
          rw [Nat.min_eq_left c1, Nat.min_eq_left (by omega : b ≤ m)] at this; omega
      · rw [ite_eq_right (by omega), Nat.min_eq_right (by omega : m + 1 ≤ a), Nat.min_eq_right (by omega : m + 1 ≤ b)]
        rw [Nat.min_eq_right (by omega : m ≤ a), Nat.min_eq_right (by omega : m ≤ b)] at this; omega
  have := key n (Nat.le_refl n); rw [Nat.min_eq_left (by omega), Nat.min_eq_left hb] at this; omega

variable {t : Table} (ok : t.check = true)
include ok
/-- **(2a) Nothing stands after what it needs.** So there is no circle. -/
theorem order_ok {u y} (e : t.Edge u y) : u < y := ((good_of_check ok).1.edge e).1
/-- **(1, 2b) What falls when `x` goes is the stretch of `x`:** no place too many, none missing. -/
theorem stretch_ok {x y} (h0 : 0 < x) (hy : y < t.n) : Falls t.Edge (· = x) y ↔ x ≤ y ∧ y < t.stop x := by
  have g := (good_of_check ok).1
  simp only [Falls, live g hy, true_and, reach_iff g h0 hy, Classical.not_not]
/-- The stretch is the branch of `x` in the tree of dominators. -/
theorem dom_ok {x y} (h0 : 0 < x) (hy : y < t.n) : Dom t.Edge x y ↔ Anc t.up x y := by
  rw [← falls_iff_dom, stretch_ok ok h0 hy, anc_iff (good_of_check ok).1 y hy]
/-- Two stretches are one inside the other or apart. -/
theorem nested_ok {x x' : Nat} (h : x ≤ x') (h' : x' < t.stop x) (hx' : x' < t.n) : t.stop x' ≤ t.stop x := by
  have g := (good_of_check ok).1; exact (anc_stop g ((anc_iff g x' hx').2 ⟨h, h'⟩) hx').2
/-- **(2c) The lines saved are one subtraction.** -/
theorem lines_ok {x} (h0 : 0 < x) (hx : x < t.n) [DecidablePred (Falls t.Edge (· = x))] :
    t.sum (t.stop x) - t.sum x = lines t.weight (fun y => decide (Falls t.Edge (· = x) y)) t.n := by
  have ⟨g, hs⟩ := good_of_check ok; have := g.self hx
  have h := lines_stretch hs (a := x) (b := t.stop x) (by omega) this.2
  have e : lines t.weight (fun y => decide (Falls t.Edge (· = x) y)) t.n = lines t.weight (fun y => decide (x ≤ y ∧ y < t.stop x)) t.n := by
    unfold lines; congr 2; apply List.filter_congr; intro y hy; exact decide_eq_decide.2 (stretch_ok ok h0 (List.mem_range.1 hy))
  omega
end Struct
