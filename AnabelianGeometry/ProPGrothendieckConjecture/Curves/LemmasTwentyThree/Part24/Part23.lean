import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial ProPGrothendieck.CurveTowers.S
open scoped Pointwise
theorem isPlace_of_ne_top_of_algebraic_over_prime_field {p : ℕ} (hp : p.Prime) {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c) {W : ValuationSubring E} (o : W ≠ ⊤) : IsPlaceTrivialOnConstants k W := by
  refine ⟨o, fun x a => ?_⟩
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  obtain ⟨i, i0, q⟩ := hk c
  refine (W.valuation_le_one_iff _).1 (not_lt.1 fun r => ?_)
  have := pow_lt_pow_right₀ r (Nat.one_lt_pow i0 hp.one_lt)
  rw [pow_one, ← map_pow, ← map_pow, q] at this
  exact this.false
theorem forall_ne_smul_or_of_transcendental_div {k E : Type} [Field k] [Field E] [Algebra k E] {y z : E} (t : Transcendental k (y / z)) (w : E) : (∀ c : k, y ≠ c • w) ∨ ∀ c : k, z ≠ c • w := by
  by_contra! o
  obtain ⟨⟨c, rfl⟩, c', rfl⟩ := o
  refine t ?_
  obtain rfl | w0 := eq_or_ne w 0
  · simpa using isAlgebraic_zero
  · rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_right _ _ w0, ← map_div₀]
    exact isAlgebraic_algebraMap _
end ProPGrothendieck.CurveTowers.W
