/-- Twice a number. -/
def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega

@[simp] theorem double_zero : double 0 = 0 := rfl

theorem never_used (n : Nat) : n + 0 = n := by omega
