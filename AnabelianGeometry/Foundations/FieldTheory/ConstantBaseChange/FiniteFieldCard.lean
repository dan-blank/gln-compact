import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.RootApproximation

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem aeval_mem_valuationSubring_of_finite {k M : Type} [Field k] [Field M] [Algebra k M] [Finite k]
    (v : ValuationSubring M) (y : M) (hy : y ∈ v) (Q : k[X]) : aeval y Q ∈ v := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact v.add_mem _ _ hf hg
  | monomial m c =>
    rw [aeval_monomial]
    refine v.mul_mem _ _ ?_ (v.pow_mem hy m)
    exact mem_of_pow_eq_self_of_two_le v _ (Nat.card k) (two_le_natCard_field k)
      (by rw [← map_pow, pow_natCard_eq_self₂])

theorem aeval_ne_zero_of_transcendental₂ {k M : Type} [Field k] [Field M] [Algebra k M] (y : M)
    (hy : Transcendental k y) (Q : k[X]) (hQ : Q ≠ 0) : aeval y Q ≠ 0 :=
  fun h => hy ⟨Q, hQ, h⟩

theorem ne_zero_of_transcendental_field {k M : Type} [Field k] [Field M] [Algebra k M] (y : M)
    (hy : Transcendental k y) : y ≠ 0 := by
  have := aeval_ne_zero_of_transcendental₂ y hy X X_ne_zero
  simpa using this

end KummerReductionSourceData
end G
end PadicSections
