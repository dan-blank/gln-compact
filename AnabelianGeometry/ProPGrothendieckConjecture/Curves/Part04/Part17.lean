import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem pow_appr_prod_eq_prod_pow_appr {p : ℕ} [Fact p.Prime] {K I : Type} [CommMonoid K] {z : K} {m : ℕ} (h : z ^ p ^ m = 1) (s : Finset I) (a : I → Multiplicative ℤ_[p]) :
    z ^ (∏ i ∈ s, a i).toAdd.appr m = ∏ i ∈ s, z ^ (a i).toAdd.appr m := by
  rw [Finset.prod_pow_eq_pow_sum]
  refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) h
  rw [Nat.cast_sum, toAdd_prod]
  exact map_sum (PadicInt.toZModPow m) _ s
theorem logDeriv_mul_prod_eq_add_sum {k K I : Type} [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (s : Finset I) {a : I → K} (h : ∀ i, a i ≠ 0) {w : K} (o : w ≠ 0) :
    D (w * ∏ i ∈ s, a i) / (w * ∏ i ∈ s, a i) = D w / w + ∑ i ∈ s, D (a i) / a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s n u =>
    have := mul_ne_zero o (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ s) => h i)
    have := h i
    rw [Finset.prod_insert n, Finset.sum_insert n, add_left_comm, ← u, mul_left_comm, D.leibniz (a i), smul_eq_mul, smul_eq_mul]
    generalize w * ∏ i ∈ s, a i = b at *
    field_simp
    ring
end ProPGrothendieck.CurveTowers.F
