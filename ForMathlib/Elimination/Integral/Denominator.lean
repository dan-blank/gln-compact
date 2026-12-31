import ForMathlib.Elimination.Integral.Growth
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial Set

namespace Size

variable {K ι τ : Type} [Field K] [CharZero K] [Fintype ι] {σ : GrowthScale} {s g : ℕ}

theorem integralGrowth_leadingCoeff_mul {L : Type} [CommRing L] {t : τ → L} {a : L}
    {P : Polynomial L} (ne : P ≠ 0)
    (small : P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' range t)))
    (root : P.IsRoot a) : IntegralGrowth g (g + 1) t (P.leadingCoeff * a) := by
  have coeff (i) : IntegralGrowth g g t (P.coeff i) :=
    .of_mem_smallPolyValues (polynomial_coeff_mem_smallPolyValues small i)
  refine .of_monic_of_isRoot (Polynomial.monic_integralNormalization ne)
    (Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id L) root fun _ ↦ id) fun i lt ↦ ?_
  rw [Polynomial.natDegree_integralNormalization] at lt ⊢
  rw [Polynomial.integralNormalization_coeff_ne_natDegree lt.ne,
    show P.natDegree - i = 1 + (P.natDegree - 1 - i) by omega, one_add_mul]
  exact (coeff i).mul ((coeff _).pow _)

variable {k : Type} [Field k] [CharZero k] [Algebra k K]

end Size
