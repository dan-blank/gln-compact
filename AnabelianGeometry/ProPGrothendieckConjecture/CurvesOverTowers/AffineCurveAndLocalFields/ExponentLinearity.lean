import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.LeadingTerm

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace Filter Topology PadicInt
variable {p : ℕ} [Fact p.Prime]
attribute [local instance high] ratSMulPadicComplex ratModulePadicComplex
theorem lb_mv (L : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] L] {a : Qb p} (m : a ∈ L) (a0 : a ≠ 0) (n : ¬ IsOfFinOrder a) :
    ∃ g : Qb p ≃ₐ[L] Qb p, (∀ k x, x ^ p ^ k = 1 → g x = x) ∧ ∃ k r, r ^ p ^ k = a ∧ g r ≠ r := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, ξ, hξ, τ, hτ, ne⟩ := AbsoluteGenusZero.exists_rootOfUnity_moved_by_inertia L
  obtain ⟨k, hk⟩ := AbsoluteGenusZero.rootsMovedByInertia_holds p L a (p ^ j) m a0 n (NeZero.ne _)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (pow_pos hp.pos k)
  obtain ⟨σ, hσ, mv⟩ := hk k le_rfl r rfl
  have r0 : r ≠ 0 := fun e => a0 (by rw [e, zero_pow (NeZero.ne _)])
  have q (g : Qb p ≃ₐ[L] Qb p) : ∃ e, e ^ p ^ k = 1 ∧ g r = e * r := ⟨g r / r, by rw [div_pow, ← map_pow, show g (r ^ p ^ k) = r ^ p ^ k from g.commutes ⟨_, m⟩, div_self a0], (div_mul_cancel₀ _ r0).symm⟩
  refine ⟨(σ * τ)⁻¹ * (τ * σ), fun i x h => (AbsoluteGenusZero.commutator_mem_inertia_fixing (A := {x}) hτ ?_).1 x rfl, k, r, rfl, fun e => ne ?_⟩
  · rintro x rfl
    have a : σ x = _ := padicCyclotomicChar_bar i x h (σ.restrictScalars _)
    have b : τ x = _ := padicCyclotomicChar_bar i x h (τ.restrictScalars _)
    rw [a, map_pow, b, map_pow, a, pow_right_comm]
  obtain ⟨ε, e1, e2⟩ := q σ
  obtain ⟨η, f1, f2⟩ := q τ
  have e : τ (σ r) = σ (τ r) := ((σ * τ).symm_apply_eq).1 e
  rw [e2, f2, map_mul, map_mul, hσ.1 η f1, e2, f2, mul_left_comm η] at e
  have e := mul_right_cancel₀ (f2 ▸ (map_ne_zero τ).2 r0) e
  obtain ⟨i, -, o⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one e1)
  obtain l | l := le_total i j
  · exact (mv (by rw [map_pow, e2, mul_pow, orderOf_dvd_iff_pow_eq_one.1 (o ▸ pow_dvd_pow p l), one_mul])).elim
  obtain ⟨s, -, rfl⟩ := (o ▸ IsPrimitiveRoot.orderOf ε).eq_pow_of_pow_eq_one (ξ := ξ) (orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one hξ).trans (pow_dvd_pow p l)))
  rw [map_pow, e]
end ProPGrothendieck.CurvesOverTowers
