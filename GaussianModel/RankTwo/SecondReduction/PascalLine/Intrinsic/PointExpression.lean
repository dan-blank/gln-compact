import GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.PolynomialTerms

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open Finset
open scoped Polynomial

section
variable {E : Type} [Field E] {I α β : Type*} [Lattice α] [OrderBot α] [Lattice β] [OrderBot β] (X Y : Option E → ℕ → α)

def stair (o o' : Option E) (w : ℕ) : α := (range (w + 1)).sup fun k => X o k ⊓ Y o' (w - k)

def pencil (n : ℕ) (p q : E) : α :=
  (range (n - 3)).sup fun w => stair X Y none none (w + 4) ⊓ stair X Y (some p) (some q) w ⊓ stair X Y (some 0) (some 0) w

def used (a p : E) : Set (Option E) := {none, some 0, some a, some p}

end

variable {E K : Type} [Field E] [Field K] {φ : E →+* K} {B : Submodule K K[X][X]} {d n w : ℕ} {r m b : K} {a s p q : E}

@[simp] def Has : Option E → ℕ → ℕ → Prop
  | none, k, i => i < k
  | some _, k, i => k ≤ i

variable (φ B d) in
def fst (o : Option E) (k : ℕ) : Submodule K K[X][X] := B ⊓ blocks d 0 (φ (o.getD 0)) 0 fun i _ => Has o k i

variable (φ B d) in
def snd (o : Option E) (k : ℕ) : Submodule K K[X][X] := B ⊓ blocks d 0 0 (φ (o.getD 0)) fun _ j => Has o k j

local macro "change_blocks" : term => `(blocks_le (by (try simp only [Has, Option.getD, map_zero]); grind))

theorem fst_inf_snd (o o' k l) : fst φ B d o k ⊓ snd φ B d o' l ≤ blocks d 0 (φ (o.getD 0)) (φ (o'.getD 0)) fun i j => Has o k i ∧ Has o' l j := by
  rw [← blocks_inf]
  refine inf_le_inf (inf_le_right.trans ?_) (inf_le_right.trans ?_)
  · cases o <;> exact change_blocks
  · cases o' <;> exact change_blocks

theorem total_le : stair (fst φ B d) (snd φ B d) none none w ≤ blocks d r m b (· + · < w) := Finset.sup_le fun _ _ => (fst_inf_snd ..).trans change_blocks

theorem order_le (e : r * φ q + m = φ p) : stair (fst φ B d) (snd φ B d) (some p) (some q) w ≤ blocks d r m (φ q) (w ≤ · + · + 1) :=
  Finset.sup_le fun _ _ => (fst_inf_snd ..).trans change_blocks

variable (box : blocks d 0 0 0 (· < n ∧ · < n) ≤ B)
include box

theorem le_total (l : w ≤ n) : blocks d r m b (· + · + 3 ≤ w) ≤ stair (fst φ B d) (snd φ B d) none none w :=
  le_trans (b := blocks d 0 0 0 (· + · + 2 ≤ w)) change_blocks <| blocks_cover fun i j _ => le_sup_of_le (b := i + 1) (by grind) <|
    le_inf (le_inf (le_trans change_blocks box) change_blocks) (le_inf (le_trans change_blocks box) change_blocks)

theorem le_order (e : r * φ q + m = φ p) : (blocks d r m (φ q) fun i j => w ≤ i + j - 1 ∧ i + j + 2 ≤ n) ≤ stair (fst φ B d) (snd φ B d) (some p) (some q) w :=
  le_trans (b := blocks d (0 : K) (φ p) (φ q) fun i j => w ≤ i + j ∧ i + j < n) change_blocks <| blocks_cover fun i j _ => le_sup_of_le (b := min i w) (by grind) <|
    le_inf (le_inf (le_trans change_blocks box) change_blocks) (le_inf (le_trans change_blocks box) change_blocks)

variable {x : E} (slope : r * φ q = φ p) (point : r * φ s + φ x = φ a)
include slope point

end RankTwoForms.Integers.Pascal.Intrinsic
