import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Ideal.Basic

noncomputable section
namespace RankTwoForms.Planes.Pascal
open Finset Polynomial fwdDiff fwdDiff_aux
variable {M : Type*} [AddCommGroup M] {p : ℕ}

theorem newton {n : ℕ} {f : ℤ → M} (h : Δ_[1]^[n] f = 0) (t : ℤ) : f t = ∑ l ∈ range n, Ring.choose t l • Δ_[1]^[l] f 0 := by
  induction n generalizing f t with
  | zero => simpa using congrFun h t
  | succ n ih =>
    have P : Function.Periodic (fun t : ℤ => f t - ∑ l ∈ range (n + 1), Ring.choose t l • Δ_[1]^[l] f 0) 1 := fun t => by
      simp only [sum_range_succ', Ring.choose_succ_succ, add_smul, sum_add_distrib, Function.iterate_succ_apply, ← ih (f := Δ_[1] f) h t,
        Ring.choose_zero_right]
      rw [fwdDiff]; abel
    simpa [sum_range_succ', sub_eq_zero] using P.int_mul_eq t

namespace Mahler
variable {O : Type*} [CommRing O]

def ann (f : O → M) : Ideal ℤ[X] where
  carrier := {A | aeval (fwdDiffₗ O M 1) A f = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem mem_ann {f : O → M} {q n : ℕ} : ((X + 1) ^ q - 1) ^ n ∈ ann f ↔ Δ_[(q : O)]^[n] f = 0 := by
  have : shiftₗ O M 1 ^ q - 1 = fwdDiffₗ O M q := by ext f t; simp [shiftₗ_pow_apply, fwdDiff]
  rw [← coe_fwdDiffₗ_pow, ← this]; simp [ann, shiftₗ]

theorem step {k n l : ℕ} {f : O → ZMod (p ^ k)} {A B : ℤ[X]} (d : (p : ℤ[X]) ∣ B - A) (h : A ^ n ∈ ann f) (L : n + k ≤ l + 1) :
    B ^ l ∈ ann f := by
  have : (p : ℤ[X]) ^ k ∈ ann f := by
    change aeval (fwdDiffₗ O (ZMod (p ^ k)) 1) _ f = 0
    rw [← Nat.cast_pow, map_natCast]; ext t; rw [Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self]; simp
  simpa using Ideal.add_pow_mem_of_pow_mem_of_le _ h (Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd d k) this) L

theorem frobenius (h : p.Prime) (e : ℕ) : (p : ℤ[X]) ∣ (X + 1) ^ p ^ e - 1 - X ^ p ^ e := by
  obtain ⟨r, H⟩ := exists_add_pow_prime_pow_eq h (X : ℤ[X]) 1 e
  exact ⟨X * r, by rw [H]; ring⟩

end Mahler

end RankTwoForms.Planes.Pascal
