import Mathlib
import ZilberPink.ModularTori.Defs
import ZilberPink.ModularCurves.GeneralField.ModularRelationAlgebraic
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import ZilberPink.Modular.ModularTorusHeights.CurveHeights
import ZilberPink.Modular.ModularTorusHeights.ModularPolynomial
import ZilberPink.Modular.ModularTorusHeights.IsogenyHeight
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularTori.IntegerModularPolynomials

open Polynomial ZilberPinkModularCurves IsogenyEstimate ZilberPinkModular.MixedModularTorusHeights ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

theorem coeff_swap (p : ℂ[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, mul_comm, coeff_C_mul, coeff_map, coeff_monomial, mul_comm,
      coeff_C_mul, coeff_X_pow]
    by_cases h : i = n <;> simp [h, eq_comm]

theorem natDegree_swap_le {p : ℂ[X][X]} {m : ℕ} :
    (Bivariate.swap p).natDegree ≤ m ↔ ∀ i, (p.coeff i).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h i j hj => by rw [← coeff_swap, h j hj, coeff_zero],
    fun h j hj => ext fun i => (coeff_swap p i j).trans (h i j hj)⟩

theorem exists_sep {Φ : ℂ[X][X]} (hΦ : Φ.Monic) : ∃ (Ψ : ℂ[X][X]) (w : ℂ[X]), Ψ.Monic ∧ Ψ ∣ Φ ∧
    (∀ x y, evalEval x y Ψ = 0 ↔ evalEval x y Φ = 0) ∧ w ≠ 0 ∧
      ∀ a, w.eval a ≠ 0 → (Ψ.map (evalRingHom a)).Separable := by
  classical
  let K := FractionRing ℂ[X]
  have hi := IsFractionRing.injective ℂ[X] K
  obtain ⟨g, n, h1, h2, h3⟩ := exists_squarefree_dvd_pow_of_ne_zero (hΦ.map (algebraMap _ K)).ne_zero
  obtain ⟨Ψ, hΨ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hΦ (normalize_dvd_iff.2 h2)
  have hm := monic_normalize h1.ne_zero
  rw [hm.leadingCoeff, C_1, mul_one] at hΨ
  have hΨm : Ψ.Monic := monic_of_injective hi (hΨ ▸ hm)
  have d1 : Ψ ∣ Φ := (map_dvd_map _ hi hΨm).1 (hΨ ▸ normalize_dvd_iff.2 h2)
  have d2 : Φ ∣ Ψ ^ n := (map_dvd_map _ hi hΦ).1 (by
    rw [Polynomial.map_pow, hΨ]
    exact h3.trans (pow_dvd_pow_of_dvd (dvd_normalize_iff.2 dvd_rfl) n))
  have hs : (Ψ.map (algebraMap _ K)).Separable := hΨ ▸ PerfectField.separable_iff_squarefree.2
    (h1.squarefree_of_dvd (normalize_dvd_iff.2 dvd_rfl))
  have hr : ∀ (S : Type) [Field S] [CharZero S] (φ : ℂ[X] →+* S),
      resultant (Ψ.map φ) (derivative (Ψ.map φ)) = φ (resultant Ψ (derivative Ψ)) := fun S _ _ φ => by
    rw [← resultant_map_map, natDegree_derivative, natDegree_derivative, hΨm.natDegree_map,
      derivative_map]
  refine ⟨Ψ, resultant Ψ (derivative Ψ), hΨm, d1, fun x y => ⟨fun h => ?_, fun h => ?_⟩,
    fun h => resultant_ne_zero _ _ hs (by rw [hr, h, map_zero]), fun a ha =>
      (isUnit_resultant_iff_isCoprime (hΨm.map _)).1 (hr ℂ _ ▸ Ne.isUnit ha)⟩
  · obtain ⟨c, rfl⟩ := d1
    rw [evalEval_mul, h, zero_mul]
  · obtain ⟨c, hc⟩ := d2
    have := congrArg (evalEval x y) hc
    rw [evalEval_mul, h, zero_mul, evalEval_pow] at this
    exact eq_zero_of_pow_eq_zero this

theorem coeff_fixed {Ψ : ℂ[X][X]} {w : ℂ[X]} {N : ℕ} (hm : Ψ.Monic) (hw : w ≠ 0)
    (hs : ∀ a, w.eval a ≠ 0 → (Ψ.map (evalRingHom a)).Separable)
    (hz : ∀ x y, evalEval x y Ψ = 0 ↔ ModRel N x y) (σ : ℂ →+* ℂ) (i : ℕ) :
    (Ψ.coeff i).map σ = Ψ.coeff i := by
  refine eq_of_infinite_eval_eq _ _ (((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).sdiff (finite_setOfPred_isRoot hw)).mono ?_)
  rintro _ ⟨⟨a, rfl⟩, ha⟩
  have h1 : Ψ.map (evalRingHom (a : ℂ)) = (Ψ.map (evalRingHom (a : ℂ))).map σ := by
    refine eq_of_monic_of_dvd_of_natDegree_le ((hm.map _).map σ) (hm.map _)
      ((IsAlgClosed.splits _).dvd_of_roots_le_roots ((hm.map _).map σ).ne_zero
        ((Multiset.le_iff_subset (nodup_roots (hs a ha).map)).2 fun y hy => ?_))
      (natDegree_map σ).ge
    rw [(IsAlgClosed.splits _).roots_map] at hy
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.1 hy
    rw [roots_mem Ψ hm, hz] at hz' ⊢
    simpa using ZilberPinkModularCurves.G.modularRelTransport_holds σ N a z hz'
  have h2 := congrArg (·.coeff i) h1
  simp only [coeff_map, coe_evalRingHom] at h2
  rw [Set.mem_ofPred_eq, eval_natCast_map, ← h2]

theorem coeff_height : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (N : ℕ) (Ψ : ℂ[X][X]), Ψ.Monic → Ψ.natDegree ≤ N ^ 4 →
    (∀ i, (Ψ.coeff i).natDegree ≤ N ^ 4) → (∀ x y, evalEval x y Ψ = 0 → ModRel N x y) → ∀ i j,
      IsAlgebraic ℚ ((Ψ.coeff i).coeff j) ∧ hgt ((Ψ.coeff i).coeff j) ≤ κ * ((N ^ 4 : ℕ) + 1) ^ 6 := by
  obtain ⟨C2, hC2, h2⟩ := H2_holds
  obtain ⟨C, hC, hl⟩ := lagrangeInterpolationHeightBound_holds
  refine ⟨C * (C * (3 * C2 + 3) + 1), by positivity, fun N Ψ hm hd hd' hz i j => ?_⟩
  have hN : Real.log N ≤ (N ^ 4 : ℕ) := (Real.log_le_self (Nat.cast_nonneg _)).trans
    (Nat.cast_le.2 (Nat.le_self_pow (by norm_num) N))
  generalize N ^ 4 = m at *
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m + 1 := ⟨_, rfl⟩
  have u1 : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlog : Real.log ((m : ℝ) + 2) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (x := (m : ℝ) + 2) (by positivity)]
  have hnat : ∀ a : ℕ, a ≤ m → hgt (a : ℂ) ≤ u := fun a ha => (height_natCast_le_add_one a).trans (by
    rw [hu]; exact add_le_add (Nat.cast_le.2 ha) le_rfl)
  have key : ∀ a : ℕ, a ≤ m → ∀ b : ℕ, b ≤ m →
      IsAlgebraic ℚ ((Ψ.map (evalRingHom (a : ℂ))).eval (b : ℂ)) ∧
        hgt ((Ψ.map (evalRingHom (a : ℂ))).eval (b : ℂ)) ≤ (3 * C2 + 2) * u ^ 2 := by
    intro a ha b hb
    have hr : ∀ z ∈ (Ψ.map (evalRingHom (a : ℂ))).roots.map ((b : ℂ) - ·),
        IsAlgebraic ℚ z ∧ hgt z ≤ (3 * C2 + 2) * u := by
      intro z hz'
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz'
      have hR := hz _ _ ((roots_mem Ψ hm _ _).1 hy)
      have hy := ZilberPinkModularCurves.C.modularRelAlgebraic_holds N _ _ hR (isAlgebraic_natCast a)
      refine ⟨(isAlgebraic_natCast b).sub hy, ?_⟩
      have k1 := heightAddLe_holds b (-y) (isAlgebraic_natCast b) hy.neg
      have k2 := heightZpowEq_holds (-y) 2 hy.neg
      rw [Even.neg_zpow (by decide), heightZpowEq_holds y 2 hy] at k2
      norm_num at k2
      have k3 := (h2 N _ _ hR (isAlgebraic_natCast a)).trans
        (mul_le_mul_of_nonneg_left (c := 3 * u) (by linarith [hnat a ha]) hC2.le)
      rw [sub_eq_add_neg]
      linarith [hnat b hb, Real.log_two_lt_d9]
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hm.map _)]
    refine ⟨(alg_mem _).2 (multiset_prod_mem _ fun z hz => (alg_mem _).1 (hr z hz).1),
      (height_multiset_prod_le_sum _ fun z hz => (hr z hz).1).trans
        ((Multiset.sum_le_card_nsmul _ ((3 * C2 + 2) * u) fun t ht => ?_).trans ?_)⟩
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ht
      exact (hr z hz).2
    · have : (((Ψ.map (evalRingHom (a : ℂ))).roots.card : ℕ) : ℝ) ≤ m :=
        Nat.cast_le.2 ((card_roots' _).trans (natDegree_map_le.trans hd))
      rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul, mul_comm, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨k1, k2⟩ := hl m (Ψ.coeff i) (C * (3 * C2 + 3) * u ^ 4) (hd' i) (fun a ha => by
    obtain ⟨k1, k2⟩ := hl m _ _ (natDegree_map_le.trans hd) (key a ha) i
    rw [coeff_map, coe_evalRingHom] at k1 k2
    refine ⟨k1, k2.trans ?_⟩
    rw [← hu]
    refine (mul_le_mul_of_nonneg_left (c := (3 * C2 + 3) * u ^ 2) ?_ (by positivity)).trans_eq
      (by ring)
    linarith [le_self_pow₀ u1 two_ne_zero]) j
  refine ⟨k1, k2.trans ?_⟩
  rw [← hu]
  refine (mul_le_mul_of_nonneg_left (c := (C * (3 * C2 + 3) + 1) * u ^ 4) ?_
    (by positivity)).trans_eq (by ring)
  linarith [le_self_pow₀ u1 four_ne_zero]

theorem exists_int : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ N : ℕ, 1 ≤ N → ∃ (a : ℕ × ℕ → ℤ) (d D : ℕ), d ≤ N ^ 4 ∧
    D ≠ 0 ∧ (∀ j ≤ N ^ 4, a (d, j) = if j = 0 then (D : ℤ) else 0) ∧
    (∀ p, ((a p).natAbs : ℝ) ≤ Real.exp (κ * ((N ^ 4 : ℕ) + 1) ^ 8)) ∧ ∀ x y : ℂ,
      ∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1), a p * x ^ p.2 * y ^ p.1 = 0 ↔
        ModRel N x y := by
  obtain ⟨κ, hκ, hh⟩ := coeff_height
  refine ⟨2 * κ, by positivity, fun N hN => ?_⟩
  obtain ⟨m, Φ, hm, hΦ, h1, h2, h3⟩ := ModularPolynomialHeights.H1_holds N hN
  obtain ⟨Ψ, w, hΨ, hd, hz, hw, hs⟩ := exists_sep hΦ
  have hz' : ∀ x y, evalEval x y Ψ = 0 ↔ ModRel N x y := fun x y => (hz x y).trans (h3 x y)
  have d1 : Ψ.natDegree ≤ N ^ 4 := (natDegree_le_of_dvd hd hΦ.ne_zero).trans (h1.trans hm)
  have d2 : ∀ i, (Ψ.coeff i).natDegree ≤ N ^ 4 := natDegree_swap_le.1
    ((natDegree_le_of_dvd (map_dvd Bivariate.swap hd) (by simpa using hΦ.ne_zero)).trans
      (natDegree_swap_le.2 fun i => (h2 i).trans hm))
  have hc := hh N Ψ hΨ d1 d2 fun x y => (hz' x y).1
  choose r hr using fun p : ℕ × ℕ => ZilberPinkModularCurves.C.G0b_holds ℚ _ (hc p.1 p.2).1 fun σ =>
    (coeff_map _ _).symm.trans (congrArg (·.coeff p.2) (coeff_fixed hΨ hw hs hz' σ p.1))
  simp only [eq_ratCast] at hr
  generalize N ^ 4 = n at *
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (κ * (n + 1) ^ 6) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := hE ▸ Real.one_le_exp (by positivity)
  have hb : ∀ p, ((max (r p).num.natAbs (r p).den : ℕ) : ℝ) ≤ E := fun p => by
    have := (hc p.1 p.2).2
    rw [← hr, H0Rest.height_ratCast_eq_logHeight, Rat.logHeight₁_eq_log_max] at this
    exact hE ▸ (Real.log_le_iff_le_exp (Nat.cast_pos.2 (lt_max_of_lt_right (r p).pos))).1 this
  obtain ⟨s, hs'⟩ : ∃ s, s = Finset.range (n + 1) ×ˢ Finset.range (n + 1) := ⟨_, rfl⟩
  have ha : ∀ p ∈ s, (((r p).num * (∏ q ∈ s.erase p, (r q).den : ℕ) : ℤ) : ℂ) =
      (∏ q ∈ s, (r q).den : ℕ) * (Ψ.coeff p.1).coeff p.2 := fun p hp => by
    rw [← hr, ← Finset.prod_erase_mul _ _ hp, Nat.cast_mul, mul_assoc, Int.cast_mul,
      Int.cast_natCast, mul_comm]
    congr 1
    exact_mod_cast (Rat.den_mul_eq_num (r p)).symm
  have hD : ∏ q ∈ s, (r q).den ≠ 0 := (Finset.prod_pos fun q _ => (r q).pos).ne'
  refine ⟨fun p => (r p).num * (∏ q ∈ s.erase p, (r q).den : ℕ), Ψ.natDegree, _, d1, hD,
    fun j hj => Int.cast_injective (α := ℂ) ?_, fun p => ?_, fun x y => ?_⟩
  · rw [ha _ (by simp [hs']; omega), hΨ.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have k1 : ∏ q ∈ s.erase p, ((r q).den : ℝ) ≤ E ^ ((n + 1) ^ 2) := by
      refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q _ =>
        (Nat.cast_le.2 (le_max_right _ _)).trans (hb q)).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ E1 (Finset.card_erase_le.trans (by simp [hs', sq]))
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_prod]
    refine (mul_le_mul (((Nat.cast_le.2 (le_max_left _ _)).trans (hb p)).trans
      (le_self_pow₀ E1 (n := (n + 1) ^ 2) (by positivity))) k1 (by positivity)
        (by positivity)).trans_eq ?_
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  · rw [← hz', ← hs', Finset.sum_congr rfl fun p hp => by rw [ha p hp, mul_assoc, mul_assoc],
      ← Finset.mul_sum, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 hD), evalEval_eq_eval_map,
      eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans d1)), hs', Finset.sum_product]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (d2 i)), Finset.sum_mul]
    simp only [mul_assoc]

end ModularTori.IntegerModularPolynomials
