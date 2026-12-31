import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.IdempotentTraces

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
open AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport (aeval_apply_eq_eval_smul_of_eigenvector₄ apply_aeval_lagrange_basis exists_trace_eq_natCast_of_idempotent)
open Polynomial

theorem exists_trace_pow_mul_idempotent_eq_intCast₂ {K W : Type} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (A e : Module.End K W) (S : Finset ℤ)
    (hA : aeval A (∏ k ∈ S, (X - C (k : K))) = 0) (he : e * e = e) (hAe : A * e = e * A)
    (j : ℕ) : ∃ m : ℤ, LinearMap.trace K W (A ^ j * e) = m := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.prod_empty, map_one] at hA
    refine ⟨0, ?_⟩
    have : A ^ j * e = 0 := by rw [← mul_one (A ^ j * e), hA, mul_zero]
    simp [this]
  set v : ℤ → K := fun k => (k : K) with hvdef
  have hv : Set.InjOn v S := fun a _ b _ h => Int.cast_injective h
  have hN : aeval A (Lagrange.nodal S v) = 0 := by rw [Lagrange.nodal_eq]; exact hA
  set E : ℤ → Module.End K W := fun k => aeval A (Lagrange.basis S v k) with hEdef
  have hsum : ∑ k ∈ S, E k = 1 := by
    simp only [E, ← map_sum, Lagrange.sum_basis hv hS, map_one]
  have hq : ∀ (q : K[X]) (k : ℤ), k ∈ S → aeval A q * E k = algebraMap K _ (q.eval (v k)) * E k := by
    intro q k hk
    ext x
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      aeval_apply_eq_eval_smul_of_eigenvector₄ A (v k) (E k x) (apply_aeval_lagrange_basis A S v hN hk x) q]
  have hEE : ∀ k ∈ S, E k * E k = E k := by
    intro k hk
    have := hq (Lagrange.basis S v k) k hk
    rw [Lagrange.eval_basis_self hv hk, map_one, one_mul] at this
    exact this
  have hcomm : ∀ k, E k * e = e * E k := by
    intro k
    have hc : Commute A e := hAe
    show Commute (aeval A (Lagrange.basis S v k)) e
    induction Lagrange.basis S v k using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial n a =>
      rw [aeval_monomial]
      exact (show Commute (algebraMap K (Module.End K W) a) e from Algebra.commutes a e).mul_left
        (hc.pow_left n)
  have hAj : ∀ k ∈ S, A ^ j * E k = algebraMap K _ (v k ^ j) * E k := by
    intro k hk
    have := hq (X ^ j) k hk
    simpa using this
  have hsplit : A ^ j * e = ∑ k ∈ S, algebraMap K _ (v k ^ j) * (E k * e) := by
    calc A ^ j * e = A ^ j * (∑ k ∈ S, E k) * e := by rw [hsum, mul_one]
      _ = ∑ k ∈ S, A ^ j * E k * e := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := Finset.sum_congr rfl fun k hk => by rw [hAj k hk, mul_assoc]
  rw [hsplit, map_sum]
  refine Finset.sum_induction _ (fun y => ∃ m : ℤ, y = (m : K)) ?_ ⟨0, by simp⟩ ?_
  · rintro a b ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m + m', by push_cast; ring⟩
  · intro k hk
    have hid : (E k * e) * (E k * e) = E k * e := by
      rw [mul_assoc, ← mul_assoc e, ← hcomm, mul_assoc, he, ← mul_assoc, hEE k hk]
    obtain ⟨m, hm⟩ := exists_trace_eq_natCast_of_idempotent _ hid
    refine ⟨k ^ j * m, ?_⟩
    rw [← Algebra.smul_def, map_smul, hm, smul_eq_mul]
    simp [v]

end AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
