import Mathlib

namespace SteinbergRankThree.Picard.Modules.Count

open Filter Topology

variable {U : Set (ℕ × ℕ)} {f : ℕ × ℕ → ℝ} {p e : ℕ × ℕ}

structure Region (U : Set (ℕ × ℕ)) : Prop where
  succ {q : ℕ × ℕ} : q ∈ U → q + 1 ∈ U
  enter (q : ℕ × ℕ) : ∀ᶠ n : ℕ in atTop, q + n ∈ U

def steps : Set (ℕ × ℕ) := {(1, 0), (0, 1)}

def inner (U : Set (ℕ × ℕ)) : Set (ℕ × ℕ) := {p ∈ U | ∀ e ∈ steps, p + e ∈ U}

namespace Region

variable (r : Region U)

include r

theorem add (m : p ∈ U) : ∀ n : ℕ, p + n ∈ U
  | 0 => by simpa
  | n + 1 => by simpa [add_assoc] using r.succ (add m n)

protected theorem inner : Region (inner U) where
  succ {p} m := ⟨r.succ m.1, fun e s => add_right_comm p e 1 ▸ r.succ (m.2 e s)⟩
  enter p := (r.enter p).and <| (Set.toFinite {(1, 0), (0, 1)}).eventually_all.2 fun e _ => by simpa only [add_right_comm p e] using r.enter (p + e)

theorem extend {U'} (r' : Region U') (h : ∀ p ∈ U, fwdDiff 1 f p = 0) (z : ∀ p ∈ U', f p = 0) (p) (m : p ∈ U) : f p = 0 := by
  obtain ⟨n, k⟩ := (r'.enter p).exists
  refine Eq.trans (n.rec (motive := fun n : ℕ => f p = f (p + n)) (by simp) fun n e => ?_) (z _ k)
  exact e.trans (sub_eq_zero.1 (h _ (r.add m n))).symm

end Region

end SteinbergRankThree.Picard.Modules.Count
