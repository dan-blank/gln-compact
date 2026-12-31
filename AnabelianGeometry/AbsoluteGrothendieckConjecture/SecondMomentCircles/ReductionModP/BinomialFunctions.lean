import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.ReductionModP

namespace AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃
open Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem mp_toZMod_eq_of_norm_lt {x y : ℤ_[p]} (h : ‖x - y‖ < 1) :
    PadicInt.toZMod x = PadicInt.toZMod y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact (IsLocalRing.mem_maximalIdeal _).2 ((PadicInt.mem_nonunits).2 h)

theorem mp_nat_choose_pow_mul (n b j : ℕ) :
    (((p ^ n * b).choose j : ℕ) : ZMod p) =
      if p ^ n ∣ j then ((b.choose (j / p ^ n) : ℕ) : ZMod p) else 0 := by
  have h1 : ((X + 1 : (ZMod p)[X]) ^ (p ^ n * b)) = expand (ZMod p) (p ^ n) ((X + 1) ^ b) := by
    rw [pow_mul, add_pow_char_pow, one_pow, map_pow, map_add, expand_X, map_one]
  have h2 := congrArg (fun q => q.coeff j) h1
  simp only [coeff_X_add_one_pow] at h2
  rw [h2, coeff_expand (pow_pos hp.out.pos n)]
  split_ifs <;> simp [coeff_X_add_one_pow]

theorem mp_toZMod_ext {f g : ℤ_[p] → ℤ_[p]} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : ℕ, PadicInt.toZMod (f a) = PadicInt.toZMod (g a)) (z : ℤ_[p]) :
    PadicInt.toZMod (f z) = PadicInt.toZMod (g z) := by
  obtain ⟨δ1, hδ1, H1⟩ := Metric.continuous_iff.1 hf z 1 one_pos
  obtain ⟨δ2, hδ2, H2⟩ := Metric.continuous_iff.1 hg z 1 one_pos
  obtain ⟨a, ha⟩ := PadicInt.denseRange_natCast.exists_dist_lt z (lt_min hδ1 hδ2)
  rw [dist_comm] at ha
  have e1 := H1 _ (lt_of_lt_of_le ha (min_le_left _ _))
  have e2 := H2 _ (lt_of_lt_of_le ha (min_le_right _ _))
  rw [dist_eq_norm] at e1 e2
  rw [← mp_toZMod_eq_of_norm_lt p e1, ← mp_toZMod_eq_of_norm_lt p e2, h a]

theorem mp_choose_pow_mul (n j : ℕ) (z : ℤ_[p]) :
    PadicInt.toZMod (Ring.choose ((p : ℤ_[p]) ^ n * z) j) =
      if p ^ n ∣ j then PadicBinomialModP p (j / p ^ n) z else 0 := by
  have key := mp_toZMod_ext p (f := fun z => Ring.choose ((p : ℤ_[p]) ^ n * z) j)
    (g := fun z => if p ^ n ∣ j then Ring.choose z (j / p ^ n) else 0)
    ((PadicInt.continuous_choose j).comp (continuous_const.mul continuous_id))
    (by split_ifs
        · exact PadicInt.continuous_choose _
        · exact continuous_const)
    (fun a => by
      have e : ((p : ℤ_[p]) ^ n * (a : ℤ_[p])) = ((p ^ n * a : ℕ) : ℤ_[p]) := by push_cast; ring
      show PadicInt.toZMod (Ring.choose ((p : ℤ_[p]) ^ n * (a : ℤ_[p])) j) = _
      rw [e, Ring.choose_natCast, map_natCast, mp_nat_choose_pow_mul]
      split_ifs with hd
      · rw [Ring.choose_natCast, map_natCast]
      · rw [map_zero])
    z
  rw [key]
  unfold PadicBinomialModP
  split_ifs <;> simp

theorem mp_filter_dvd (n k : ℕ) :
    (Finset.range (k + 1)).filter (fun j => p ^ n ∣ j) =
      (Finset.range (k / p ^ n + 1)).image (fun j => p ^ n * j) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hj, ⟨m, rfl⟩⟩
    refine ⟨m, ?_, rfl⟩
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hpos, mul_comm]
    omega
  · rintro ⟨m, hm, rfl⟩
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hpos, mul_comm] at hm
    exact ⟨by omega, dvd_mul_right _ _⟩

theorem padicBinomialModP_add : PadicBinomialModPAdd p := by
  intro n k y z
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  unfold PadicBinomialModP
  rw [Ring.add_choose_eq k (Commute.all _ _), map_sum, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk]
  simp only [map_mul, mp_choose_pow_mul]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, mp_filter_dvd, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Nat.mul_div_cancel_left _ hpos]
    rfl
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hpos hab

theorem padicBinomialModP_level : PadicBinomialModPLevel p := by
  intro N i hi y y' hyy
  have hm : y' - y ∈ Ideal.span {(p : ℤ_[p]) ^ N} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, norm_sub_rev]
    exact hyy
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hm
  have e : y' = y + (p : ℤ_[p]) ^ N * w := by rw [mul_comm, hw]; ring
  rw [e, padicBinomialModP_add, Nat.div_eq_of_lt hi]
  simp [PadicBinomialModP]

theorem invPrimePow_pos_nat (n : ℕ) : 0 < InvPrimePow₂ p n := zpow_pos (Nat.cast_pos.2 hp.out.pos) _

def binomialModPLocConst (i : ℕ) : LocallyConstant ℤ_[p] (ZMod p) where
  toFun := PadicBinomialModP p i
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    refine ⟨Metric.closedBall y (InvPrimePow₂ p (i + 1)), ?_, Metric.mem_closedBall_self (invPrimePow_pos_nat p _).le, ?_⟩
    · exact IsUltrametricDist.isOpen_closedBall y (invPrimePow_pos_nat p _).ne'
    · intro y' hy'
      rw [Metric.mem_closedBall, dist_eq_norm] at hy'
      exact padicBinomialModP_level p (i + 1) i ((Nat.lt_pow_self hp.out.one_lt).trans_le (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ i))) y' y hy'

@[simp] theorem binomialModPLocConst_apply (i : ℕ) (y : ℤ_[p]) : binomialModPLocConst p i y = PadicBinomialModP p i y := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃
