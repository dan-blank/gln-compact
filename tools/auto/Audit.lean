/- After `n` of `N` files were tested and all are fine: how many bad ones can still hide? Core Lean only.
ASSUMED, and it is the whole weight of the number: the bad files lie anywhere with equal chance (or the tested ones were drawn by lot) INSIDE the group that is counted.
Ours are not drawn by lot, so count each group on its own (`hidden.py`). -/
namespace Hidden
/-- In how many ways `k` bad files, one after the other, can lie on `m` places. -/
def ways : Nat → Nat → Nat
  | _, 0 => 1
  | m, k + 1 => m * ways (m - 1) k

/-- The share of placements that miss all `n` tested files is at most `((N - n) / N) ^ k`. -/
theorem miss (N n : Nat) (_ : n ≤ N) : ∀ k, ways (N - n) k * N ^ k ≤ ways N k * (N - n) ^ k := by
  -- first: for fewer places the same quotient still bounds it
  have key : ∀ k d, ways (N - n - d) k * N ^ k ≤ ways (N - d) k * (N - n) ^ k := by
    intro k; induction k with
    | zero => intro d; simp [ways]
    | succ k ih =>
      intro d
      have a : (N - n - d) * N ≤ (N - d) * (N - n) := by
        by_cases c : N - n ≤ d
        · rw [Nat.sub_eq_zero_of_le c]; omega
        · have : (N - n) * N - d * N ≤ (N - n) * N - d * (N - n) := Nat.sub_le_sub_left (Nat.mul_le_mul_left d (Nat.sub_le N n)) _
          rw [Nat.sub_mul, Nat.sub_mul N d, Nat.mul_comm N (N - n)]; exact this
      have b := ih (d + 1)
      simp only [ways, Nat.pow_succ, ← Nat.sub_sub] at b ⊢
      calc (N - n - d) * ways (N - n - d - 1) k * (N ^ k * N)
          = ((N - n - d) * N) * (ways (N - n - d - 1) k * N ^ k) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ ((N - d) * (N - n)) * (ways (N - d - 1) k * (N - n) ^ k) := Nat.mul_le_mul a b
        _ = _ := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact fun k => by simpa using key k 0

/-- `k` bad files are ruled out with doubt 1 / `d`. -/
def out (N n k d : Nat) : Bool := decide (n ≤ N) && decide (d * (N - n) ^ k ≤ N ^ k)
/-- **A yes says**: were there `k` bad ones, at most one placement in `d` would have passed all tests. -/
theorem out_ok {N n k d : Nat} (h : out N n k d = true) (p : 0 < N) : d * ways (N - n) k ≤ ways N k := by
  simp only [out, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.le_of_mul_le_mul_right (c := N ^ k) ?_ (Nat.pow_pos p)
  calc d * ways (N - n) k * N ^ k = d * (ways (N - n) k * N ^ k) := Nat.mul_assoc ..
    _ ≤ d * (ways N k * (N - n) ^ k) := Nat.mul_le_mul_left _ (miss N n h.1 k)
    _ = ways N k * (d * (N - n) ^ k) := by simp only [Nat.mul_left_comm]
    _ ≤ ways N k * N ^ k := Nat.mul_le_mul_left _ h.2
end Hidden
#print axioms Hidden.out_ok

/-! ## (b) The audit: `n` of `N` skipped files, drawn by lot, are compiled all the same -/
/-- The chance that a rule which is wrong on `k` of the `N` files passes is at most 1 / `d`: `ways (N - n) k` of the `ways N k` placements of the bad ones miss the audit. -/
theorem Hidden.audit {N n k d : Nat} (h : Hidden.out N n k d = true) (p : 0 < N) : d * Hidden.ways (N - n) k ≤ Hidden.ways N k := Hidden.out_ok h p
/-- More audited is never worth less. -/
theorem Hidden.more {N n m k d : Nat} (a : n ≤ m) (b : m ≤ N) (h : Hidden.out N n k d = true) : Hidden.out N m k d = true := by
  simp only [Hidden.out, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨b, Nat.le_trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.sub_le_sub_left a N) k)) h.2⟩
-- NOT said: anything if the audited files are picked and not drawn, or if fewer than `k` are wrong (one wrong file in 100,000 is found only by compiling nearly all).
example : Hidden.out 100000 300 1000 20 = true := by decide +kernel   -- 300 audited: 1% wrong is seen, doubt 1 in 20
example : Hidden.out 100000 689 1000 1000 = true := by decide +kernel -- 689: the same, doubt 1 in 1000
example : Hidden.out 100000 6679 100 1000 = true := by decide +kernel -- 6,679: 0.1% wrong, doubt 1 in 1000
#print axioms Hidden.audit
#print axioms Hidden.more
