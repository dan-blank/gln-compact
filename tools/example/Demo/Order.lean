import Demo.Basic

theorem le_double (n : Nat) : n ≤ double n := by rw [double_eq]; omega

/-- Used only by `also_dead`, so both go. -/
theorem only_by_dead (n : Nat) : 0 ≤ double n := Nat.zero_le _

theorem also_dead (n : Nat) : 0 ≤ double n + 1 := Nat.le_succ_of_le (only_by_dead n)
