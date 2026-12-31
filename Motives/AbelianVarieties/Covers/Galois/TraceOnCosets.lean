import Mathlib

noncomputable section
namespace Cover.Galois
open Polynomial
variable {K n Γ : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n] [Group Γ]

theorem idempotent_eq_zero {A : Matrix n n K} (h : IsIdempotentElem A) (t : A.trace = 0) : A = 0 := by
  have i : IsIdempotentElem A.toLin' := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero i (by rwa [Matrix.trace_toLin'_eq])
  simpa using this

theorem isNilpotent_of_traces {A : Matrix n n K} (h : ∀ k, (A ^ (k + 1)).trace = 0) : IsNilpotent A := by
  obtain ⟨g, e, nd⟩ := A.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 A.charpoly = k at e
  rw [C_0, sub_zero] at e nd
  obtain ⟨a, b, ab⟩ := ((irreducible_X.coprime_iff_not_dvd).2 nd).pow_left (m := k + 1)
  have z (q : K[X]) : aeval A (q * (X ^ k * g)) = 0 := by rw [map_mul, ← e, A.aeval_self_charpoly, mul_zero]
  have tr (q : K[X]) : (aeval A (q * X)).trace = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, Matrix.trace_add, hp, hq, add_zero]
    | monomial j c => rw [monomial_mul_X, aeval_monomial, ← Algebra.smul_def, Matrix.trace_smul, h, smul_zero]
  have fix (q : K[X]) : aeval A (q * X ^ k) * aeval A (a * X ^ (k + 1)) = aeval A (q * X ^ k) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, ← z (-q * b)]
    congr 1
    linear_combination q * X ^ k * ab
  have idem : IsIdempotentElem (aeval A (a * X ^ (k + 1))) := by
    have := fix (a * X)
    rw [show a * X * X ^ k = a * X ^ (k + 1) by ring] at this
    generalize aeval A (a * X ^ (k + 1)) = E at this
    exact this
  have : aeval A (a * X ^ (k + 1)) = 0 := idempotent_eq_zero idem (by rw [pow_succ, ← mul_assoc, tr])
  exact ⟨k, by simpa only [this, mul_zero, one_mul, aeval_X_pow] using (fix 1).symm⟩

end Cover.Galois
