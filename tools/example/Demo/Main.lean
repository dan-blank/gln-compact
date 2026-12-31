import Demo.Order
import Demo.Copy

/-- The main result: it must stay, and so does every name in this file. -/
theorem main_result (a b : Nat) (h : a ≤ b) : a ≤ double b ∧ double a ≤ double b :=
  ⟨Nat.le_trans h (le_double b), Copy.twice_mono h⟩
