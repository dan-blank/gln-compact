import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part08
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Finset IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} (hp : p.Prime) {ζ w : K} (hζ : IsPrimitiveRoot ζ p)
  {y : F} (hy : y ^ p = algebraMap K F w) {σ : F ≃ₐ[K] F} (hσ : σ y = algebraMap K F ζ * y)
include hp hζ hy hσ

theorem galois_pow_apply_mem_adjoin_and_trace_mem_range {a : F} (ha : a ∈ K⟮y⟯) : (∀ i : ℕ, (σ ^ i) a ∈ K⟮y⟯) ∧ (σ ^ p) a = a ∧
    ∑ i ∈ range p, (σ ^ i) a ∈ (algebraMap K F).range := by
  have hi : IsIntegral K y := IsIntegral.of_pow hp.pos (hy ▸ isIntegral_algebraMap)
  have s1 : ∀ i : ℕ, (σ ^ i) y = algebraMap K F (ζ ^ i) * y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_mul, AlgEquiv.commutes, ih, pow_succ, map_mul]; ring
  have ha' : a ∈ K⟮y⟯.toSubalgebra := ha
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at ha'
  obtain ⟨q, rfl⟩ := ha'
  clear ha
  change (∀ i : ℕ, (σ ^ i) (aeval y q) ∈ K⟮y⟯) ∧ (σ ^ p) (aeval y q) = (aeval y q) ∧
    ∑ i ∈ range p, (σ ^ i) (aeval y q) ∈ (algebraMap K F).range
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, sum_add_distrib]
    exact ⟨fun i => add_mem (hq.1 i) (hr.1 i), by rw [hq.2.1, hr.2.1], add_mem hq.2.2 hr.2.2⟩
  | monomial k b =>
    have s2 : ∀ i : ℕ, (σ ^ i) (aeval y (monomial k b)) = algebraMap K F (b * (ζ ^ k) ^ i) * y ^ k := by
      intro i
      rw [aeval_monomial, map_mul, map_pow, s1, AlgEquiv.commutes]
      simp only [map_mul, map_pow]; ring
    simp only [s2]
    refine ⟨fun i => mul_mem (_root_.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self K y) _), ?_, ?_⟩
    · rw [pow_right_comm, hζ.pow_eq_one, one_pow, mul_one, aeval_monomial]
    · rw [← sum_mul, ← map_sum, ← mul_sum]
      by_cases hk : p ∣ k
      · obtain ⟨j, rfl⟩ := hk
        rw [pow_mul y, hy, ← map_pow, ← map_mul]; exact ⟨_, rfl⟩
      · rw [(hζ.pow_of_coprime k ((Nat.Prime.coprime_iff_not_dvd hp).2 hk).symm).geom_sum_eq_zero hp.one_lt]
        simp

theorem prod_pow_apply_mem_algebraMap_range [CharZero K] {a : F} (ha : a ∈ K⟮y⟯) : ∏ i ∈ range p, (σ ^ i) a ∈ (algebraMap K F).range := by
  obtain ⟨h1, h2, -⟩ := galois_pow_apply_mem_adjoin_and_trace_mem_range hp hζ hy hσ ha
  by_cases a0 : a = 0
  · subst a0; simp [hp.ne_zero]
  have e : σ (∏ i ∈ range p, (σ ^ i) a) = ∏ i ∈ range p, (σ ^ i) a := by
    have := (prod_range_succ' (fun i => (σ ^ i) a) p).symm.trans (prod_range_succ (fun i => (σ ^ i) a) p)
    simp only [h2, pow_zero, AlgEquiv.one_apply, pow_succ', AlgEquiv.mul_apply] at this
    rw [map_prod]; exact mul_right_cancel₀ a0 this
  have m : ∏ i ∈ range p, (σ ^ i) a ∈ K⟮y⟯ := prod_mem fun i _ => h1 i
  generalize ∏ i ∈ range p, (σ ^ i) a = n at e m
  have e' : ∀ i : ℕ, (σ ^ i) n = n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, e, ih]
  obtain ⟨b, hb⟩ := (galois_pow_apply_mem_adjoin_and_trace_mem_range hp hζ hy hσ m).2.2
  simp only [e', sum_const, card_range, nsmul_eq_mul] at hb
  refine ⟨(p : K)⁻¹ * b, ?_⟩
  rw [map_mul, hb, ← map_natCast (algebraMap K F), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero), map_one, one_mul]
end

theorem abv_div_le_of_le_mul {F : Type} [Field F] {v : AbsoluteValue F ℝ} {a b : F} {r : ℝ} (hr : 0 ≤ r) (h : v a ≤ r * v b) : v (a / b) ≤ r := by
  rw [map_div₀]; exact div_le_of_le_mul₀ (v.nonneg _) hr h

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
  {L : IntermediateField (Qb p) F} (h : IsNonarchimedean v)
include h

theorem abv_one_add_pow_smul_eq_one (p2 : p ≠ 2) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {η : Qb p} {G : F} (hG : v G ≤ 1) (h1 : ‖η‖ ≤ 1)
    (h2 : ‖η‖ < 1 ∨ ResidueNotPthPower v L G) : v (1 + η ^ p • G) = 1 := by
  have p0 := hp.out.ne_zero
  rw [Algebra.smul_def, map_pow]
  rcases h1.lt_or_eq with h3 | h3
  · refine abv_eq_one_of_residueCongruent h (residueCongruent_add_of_abv_lt_one h (by simp) ?_) (by simp)
    rw [mul_comm]; refine abv_mul_lt_one hG ?_
    rw [map_pow, hc]; exact pow_lt_one₀ (norm_nonneg _) h3 p0
  · have h4 := (h2.resolve_left h3.not_lt).2.2 _ (_root_.algebraMap_mem L (-η⁻¹))
    have h5 : v (algebraMap _ F η) = 1 := by rw [hc, h3]
    have h6 : algebraMap _ F η ≠ 0 := by intro e; simp [e] at h5
    refine le_antisymm (abv_add_le_of_le h (by simp) (abv_mul_le_one (abv_pow_le_one h5.le _) hG)) (h4.trans_eq ?_)
    rw [← one_mul (v _), ← one_pow p, ← h5, ← map_pow, ← map_mul, map_neg, map_inv₀, (hp.out.odd_of_ne_two p2).neg_pow,
      sub_neg_eq_add, mul_add, ← mul_pow, mul_inv_cancel₀ h6, one_pow, add_comm]

end

end ProPGrothendieck.CurveTowers.F
