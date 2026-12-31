import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.DiscriminantBounds.MinimalPolynomialBound

namespace AbsoluteGrothendieck.GaussFields.H0

open Polynomial

noncomputable section

section Phi

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def coeffDerivationPart (D' : Derivation ℤ L L) (x : L) : K[X] →+ L where
  toFun p := D' (aeval x p) - aeval x (derivative p) * D' x
  map_zero' := by simp
  map_add' p q := by simp only [map_add, add_mul]; ring

theorem coeffDerivationPart_apply (D' : Derivation ℤ L L) (x : L) (p : K[X]) :
    coeffDerivationPart D' x p = D' (aeval x p) - aeval x (derivative p) * D' x := rfl

theorem coeffDerivationPart_monomial (D : Derivation ℤ K K) (D' : Derivation ℤ L L)
    (hD' : ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)) (x : L) (n : ℕ) (a : K) :
    coeffDerivationPart D' x (monomial n a) = algebraMap K L (D a) * x ^ n := by
  rw [coeffDerivationPart_apply, aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
    Derivation.leibniz_pow, hD']
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

theorem coeffDerivationPart_mem (O : Subring K) (D : Derivation ℤ K K) (hD : ∀ a ∈ O, D a ∈ O)
    (D' : Derivation ℤ L L) (hD' : ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a))
    (x : L) (p : K[X]) (hp : ∀ i, p.coeff i ∈ O) : coeffDerivationPart D' x p ∈ polynomialAdjoinSubring O x := by
  rw [as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  refine Subring.sum_mem _ (fun i _ => ?_)
  rw [coeffDerivationPart_monomial D D' hD']
  exact mul_mem (polynomialAdjoinSubring_alg O x (hD _ (hp i))) (pow_mem (polynomialAdjoinSubring_x O x) _)

theorem coeff_derivative_mem_subring (O : Subring K) (p : K[X]) (hp : ∀ i, p.coeff i ∈ O) (i : ℕ) :
    (derivative p).coeff i ∈ O := by
  rw [coeff_derivative]
  exact mul_mem (hp _) (by exact_mod_cast natCast_mem O (i + 1))

end Phi

end

end AbsoluteGrothendieck.GaussFields.H0
