import Demo.Basic

namespace Copy

/-- The same as `double`, under another name. -/
def twice (n : Nat) : Nat := n + n

theorem twice_eq (n : Nat) : twice n = 2 * n := by unfold twice; omega

theorem twice_mono {a b : Nat} (h : a ≤ b) : twice a ≤ twice b := by
  rw [twice_eq, twice_eq]; omega

end Copy
