import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.LinearCombinations
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.GroupDeterminant
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Main

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MeasureValuedCocycles Filter Topology Finset
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {lg : ℂ_[p] → ℂ_[p]}
theorem norm_eval_eq_one_of_isUnit (c : Continuous ev) {u : padicIntMvPowerSeries p h} (U : IsUnit u) : ‖ev u‖ = 1 := by
  obtain ⟨v, e⟩ := U.exists_right_inv
  have := congrArg (‖ev ·‖) e
  simp only [map_mul, norm_mul, map_one, norm_one] at this
  exact le_antisymm (norm_le_one_of_continuous_ringHom c u) (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_continuous_ringHom c v)))
theorem exists_log_eval_eq_prime_mul_eval (H : IsPadicLogOnNormOne lg) {u : padicIntMvPowerSeries p h} (U : IsUnit u) (d : (p : padicIntMvPowerSeries p h) ∣ u - 1) : ∃ w, ∀ ev : padicIntMvPowerSeries p h →+* ℂ_[p], Continuous ev → lg (ev u) = p * ev w := by
  have : CompactSpace (padicIntMvPowerSeries p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : FirstCountableTopology (padicIntMvPowerSeries p h) := inferInstanceAs (FirstCountableTopology (_ → ℤ_[p]))
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  choose w e using fun k => dvd_sub_pow_of_dvd_sub d (k + 1)
  obtain ⟨x, φ, m, t⟩ := CompactSpace.tendsto_subseq w
  refine ⟨x, fun ev c => mul_left_cancel₀ p0 ?_⟩
  have e' : ∀ k, (ev u ^ p) ^ p ^ k - 1 = p ^ (k + 2) * ev (w k) := fun k => by simpa [← pow_mul, ← pow_succ'] using congrArg ev (e k)
  rw [← padicLog_pow_of_norm_eq_one₂ H (norm_eval_eq_one_of_isUnit c U)]
  refine tendsto_nhds_unique ((tendsto_padicLogQuotient_padicLog H ?_).comp m.tendsto_atTop) (((((c.tendsto x).comp t).const_mul _).const_mul _).congr fun k => ?_)
  · have := e' 0
    rw [pow_zero, pow_one] at this
    rw [this, norm_mul, norm_pow, norm_p_padicComplex₂]
    exact (mul_le_of_le_one_right (by positivity) (norm_le_one_of_continuous_ringHom c _)).trans (by simp [zpow_neg])
  · simp only [Function.comp_apply, padicLogQuotient, e']; field_simp; ring
theorem lo_fr {φ : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h} (c : Continuous φ) (e : ∀ a, φ (th p a) = th p a ^ p) (f) : (p : padicIntMvPowerSeries p h) ∣ f ^ p - φ f := by
  have : CharP (MvPowerSeries (Fin h) (ZMod p)) p := charP_of_injective_algebraMap (C_injective (R := ZMod p)) p
  have k : Continuous (MvPowerSeries.map (σ := Fin h) (PadicInt.toZMod (p := p))) := continuous_pi fun d => (AbsoluteGrothendieck.SurfaceGroupFreeCover.continuous_padicInt_toZMod p).comp (continuous_apply d)
  have := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := (frobenius _ p).comp (MvPowerSeries.map PadicInt.toZMod)) (e' := (MvPowerSeries.map PadicInt.toZMod).comp φ.toRingHom) (k.pow p) (k.comp c) fun i => by
    have := congrArg (MvPowerSeries.map (PadicInt.toZMod (p := p))) (e (Pi.single i 1))
    simpa [groupElement_single_eq_one_add_X, add_pow_char, frobenius_def] using this.symm) f
  refine map_natCast (C (σ := Fin h) (R := ℤ_[p])) p ▸ AbsoluteGrothendieck.SurfaceGroupFreeCover.ci_dvd p _ _ fun d => (AbsoluteGrothendieck.SurfaceGroupFreeCover.up_dvd_iff p _).2 ?_
  rw [← coeff_map, map_sub, map_pow, show _ ^ p = _ from this]; simp
end ProPGrothendieck.CharacterVariety
