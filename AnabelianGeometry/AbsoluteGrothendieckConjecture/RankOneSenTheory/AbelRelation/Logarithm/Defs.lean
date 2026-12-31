import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.Series
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SubstitutionNearIdentity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}


theorem scaledLogCoeff_def (j : Fin h) :
    (onePlusXPadicPow p j (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h) = (1 + X j) ^ p - 1 := by
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_natCast]

theorem hasSubst_one_add_X_pow_sub_one₃ : HasSubst (fun i : Fin h => (onePlusXPadicPow p i (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [scaledLogCoeff_def]; simp

theorem one_add_X_pow_char_zmod (i : Fin h) :
    ((1 + X i) ^ p : MvPowerSeries (Fin h) (ZMod p)) = 1 + X i ^ p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := map_frobenius_expand (R := ZMod p) (σ := Fin h) p hp0 (f := 1 + X i)
  rw [← this, ZMod.frobenius_zmod, map_add, expand_X, map_one]
  simp

theorem pow_sub_seriesFrobenius_dvd (c : padicIntMvPowerSeries p h) :
    ∃ w : padicIntMvPowerSeries p h, c ^ p - seriesFrobenius p c = C (p : ℤ_[p]) * w := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set π : ℤ_[p] →+* ZMod p := PadicInt.toZMod with hπ
  have hmap : MvPowerSeries.map π (c ^ p - seriesFrobenius p c) = 0 := by
    rw [map_sub, map_pow, seriesFrobenius, map_subst hasSubst_one_add_X_pow_sub_one₃]
    have ha : (fun i : Fin h => MvPowerSeries.map π (onePlusXPadicPow p i (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h)) =
        fun i => (X i : MvPowerSeries (Fin h) (ZMod p)) ^ p := by
      funext i
      rw [scaledLogCoeff_def, map_sub, map_pow, map_add, map_one, map_X, one_add_X_pow_char_zmod]
      ring
    rw [ha]
    have he : subst (fun i : Fin h => (X i : MvPowerSeries (Fin h) (ZMod p)) ^ p)
        (MvPowerSeries.map π c) = expand p hp0 (MvPowerSeries.map π c) := by
      rw [expand, coe_substAlgHom]
    rw [he, ← map_frobenius_expand (R := ZMod p) p hp0, ZMod.frobenius_zmod, MvPowerSeries.map_id,
      RingHom.id_apply, sub_self]
  have hdiv : ∀ I, ∃ w : ℤ_[p], coeff I (c ^ p - seriesFrobenius p c) = (p : ℤ_[p]) * w := by
    intro I
    have h0 : π (coeff I (c ^ p - seriesFrobenius p c)) = 0 := by
      rw [← coeff_map, hmap, map_zero]
    have hk : coeff I (c ^ p - seriesFrobenius p c) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h0
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
    obtain ⟨w, hw⟩ := hk
    exact ⟨w, hw⟩
  let w : padicIntMvPowerSeries p h := fun I => (hdiv I).choose
  refine ⟨w, ?_⟩
  ext I
  rw [coeff_C_mul]
  exact (hdiv I).choose_spec

theorem const_frob (c : padicIntMvPowerSeries p h) :
    constantCoeff (seriesFrobenius p c) = constantCoeff c := by
  have hc : c = C (constantCoeff c) + (c - C (constantCoeff c)) := by ring
  conv_lhs => rw [hc]
  rw [seriesFrobenius, subst_add hasSubst_one_add_X_pow_sub_one₃, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hasSubst_one_add_X_pow_sub_one₃ (fun i => by rw [scaledLogCoeff_def]; simp)
      (by simp), add_zero]

theorem isUnit_seriesFrobenius {c : padicIntMvPowerSeries p h} (hc : IsUnit c) : IsUnit (seriesFrobenius p c) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, const_frob]
  exact hc.map _

theorem exists_isFrobeniusLog (hp : p ≠ 2) (c : padicIntMvPowerSeries p h) (hc : IsUnit c) : ∃ ν, isFrobeniusLog p c ν := by
  obtain ⟨w, hw⟩ := pow_sub_seriesFrobenius_dvd c
  have hu := isUnit_seriesFrobenius hc
  set y : padicIntMvPowerSeries p h := w * ↑(hu.unit⁻¹) with hy
  obtain ⟨ν, hν⟩ := isScaledLog_ex y
  refine ⟨ν, y, ?_, hν⟩
  have h1 : seriesFrobenius p c * ↑(hu.unit⁻¹) = 1 := hu.mul_val_inv
  have h2 : c ^ p = seriesFrobenius p c + C (p : ℤ_[p]) * w := by rw [← hw]; ring
  rw [h2, hy]
  linear_combination (-(C (p : ℤ_[p]) * w)) * h1

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
