import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
structure NilpotentMulFiltration {R : Type} [Ring R] (F : ℕ → AddSubgroup R) : Prop where
  anti : Antitone F
  mul : ∀ {m n a b}, a ∈ F m → b ∈ F n → a * b ∈ F (m + n)
  bot : ∃ K, F K = ⊥
section
variable (p : ℕ) [Fact p.Prime] {R : Type} [Ring R] [CharP R p] {F : ℕ → AddSubgroup R} (h : NilpotentMulFiltration F)
include h
theorem NilpotentMulFiltration.pw : ∃ K, ∀ u : Rˣ, u.1 - 1 ∈ F 1 → u ^ p ^ K = 1 := by
  obtain ⟨K, e⟩ := h.bot
  refine ⟨K, fun u m => Units.ext ?_⟩
  have a : ∀ n, (u.1 - 1) ^ (n + 1) ∈ F (n + 1) := fun n => by
    induction n with
    | zero => simpa using m
    | succ n i => rw [pow_succ]; exact h.mul i m
  obtain ⟨n, b⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self (n := K) (Fact.out : p.Prime).one_lt)
  have := h.anti (show K ≤ K + n + 1 by omega) (a (K + n))
  rw [e, ← b, sub_pow_char_pow_of_commute p K (Commute.one_right _)] at this
  simpa [sub_eq_zero] using this
omit [CharP R p] in
theorem NilpotentMulFiltration.two {u v : R} (a : u - 1 ∈ F 1) (b : v - 1 ∈ F 1) : u * v - 1 - ((u - 1) + (v - 1)) ∈ F 2 := by
  have : u * v - 1 - ((u - 1) + (v - 1)) = (u - 1) * (v - 1) := by noncomm_ring
  exact this ▸ h.mul a b
def NilpotentMulFiltration.M : Submonoid Rˣ where
  carrier := {u | u.1 - 1 ∈ F 1}
  one_mem' := by simp
  mul_mem' a b := by simpa using add_mem (h.anti one_le_two (h.two a b)) (add_mem a b)
def NilpotentMulFiltration.U : Subgroup Rˣ := ⟨h.M, fun {u} m => by
  obtain ⟨K, e⟩ := h.pw p
  have := h.M.pow_mem m (p ^ K - 1)
  rwa [eq_inv_of_mul_eq_one_left ((pow_sub_one_mul (pow_ne_zero K (Fact.out : p.Prime).ne_zero) u).trans (e u m))] at this⟩
end
end ProPGrothendieck.AbsoluteGenusZero
