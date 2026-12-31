import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergStatement
import Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
section

namespace ResidualImage
open Polynomial Module

theorem pow_sub_one_eq {R : Type} [Ring R] (A : R) (n : ℕ) :
    ∃ B : R, Commute A B ∧ (1 + A) ^ n - 1 = A * (n + A * B) := by
  induction n with
  | zero => exact ⟨0, Commute.zero_right _, by simp⟩
  | succ n ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨n + B + A * B, ?_, ?_⟩
    · exact ((Nat.commute_cast A n).add_right hB).add_right ((Commute.refl A).mul_right hB)
    · rw [pow_succ', eq_add_of_sub_eq h]; push_cast
      noncomm_ring

end ResidualImage
end
section

namespace ResidualImage
open Polynomial Module LinearMap

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

omit [FiniteDimensional E V] in
theorem range_succ (A : End E V) (i : ℕ) : range (A ^ (i + 1)) = (range (A ^ i)).map A := by
  rw [pow_succ', End.mul_eq_comp, range_comp]

omit [FiniteDimensional E V] in
theorem range_succ_le (A : End E V) (i : ℕ) : range (A ^ (i + 1)) ≤ range (A ^ i) := by
  rw [pow_succ, End.mul_eq_comp]; exact range_comp_le_range _ _

theorem rank_pow {A : End E V} (hA : IsNilpotent A) (j : ℕ) :
    ∀ i, A ^ (i + j) ≠ 0 → j + 1 ≤ finrank E (range (A ^ i)) := by
  induction j with
  | zero =>
    intro i h
    rw [Nat.zero_add, Nat.one_le_iff_ne_zero]
    intro h0
    exact h (range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  | succ j ih =>
    intro i h
    have h1 := ih (i + 1) (by rwa [add_assoc, add_comm 1 j])
    have hlt : range (A ^ (i + 1)) < range (A ^ i) := by
      refine lt_of_le_of_ne (range_succ_le A i) fun he => h ?_
      have : ∀ k, range (A ^ (i + k)) = range (A ^ i) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [← add_assoc, range_succ, ihk, ← range_succ, he]
      obtain ⟨k, hk⟩ := hA
      have h2 := this k
      rw [pow_add, hk, mul_zero, range_zero] at h2
      rw [pow_add, range_eq_bot.mp h2.symm, zero_mul]
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem exists_cyc {A : End E V} (hA : IsNilpotent A) (h : A ^ (finrank E V - 1) ≠ 0) :
    ∃ v, ∀ x, ∃ (a : E) (y : V), x = a • v + A y := by
  have h1 : finrank E (V ⧸ range A) ≤ 1 := by
    have h2 := Submodule.finrank_quotient_add_finrank (range A)
    by_cases hn : finrank E V ≤ 1
    · omega
    · have := rank_pow hA (finrank E V - 2) 1 (by
        rwa [show 1 + (finrank E V - 2) = finrank E V - 1 by omega])
      rw [pow_one] at this; omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨v, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hv (Submodule.Quotient.mk x)
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hc
  obtain ⟨y, hy⟩ := hc
  exact ⟨c, y, by rw [hy]; abel⟩

end ResidualImage
end
