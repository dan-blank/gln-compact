import Reciprocity.FontaineMazur.Automorphy.ReductionTheory.Counting
import ForMathlib.Compatibility.MemLp
import Reciprocity.FontaineMazur.Automorphy.Basic.Topology

noncomputable section

open NumberField Matrix Filter Real
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm)

namespace FontaineMazurTheory.Automorphy

open Geometry

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Geometry.exists_local_index {v : Place K} {x : v.adicCompletion K} (ne : x ≠ 0) (le : ‖x‖ ≤ 1) :
    ∃ d : ℕ, d * ‖x‖ = 1 ∧ ‖(d : v.adicCompletion K)‖ ≤ ‖x‖ := by
  have one : (1 : ℝ) < Ideal.absNorm v.asIdeal := mod_cast HeightOneSpectrum.one_lt_absNorm v
  have power {y : v.adicCompletion K} (ne : y ≠ 0) : ∃ e : ℤ, ‖y‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ e := by
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (by simpa)]
    exact ⟨_, by push_cast; rfl⟩
  have small : ‖(Ideal.absNorm v.asIdeal : v.adicCompletion K)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    have lt := (norm_natCast_lt_one_iff (v := v)).2 (Ideal.absNorm_mem v.asIdeal)
    by_cases zero : (Ideal.absNorm v.asIdeal : v.adicCompletion K) = 0
    · rw [zero, norm_zero]; positivity
    obtain ⟨e, he⟩ := power zero
    rw [he, zpow_lt_one_iff_right₀ one] at lt
    rw [he, ← _root_.zpow_neg_one]
    exact zpow_le_zpow_right₀ one.le (by omega)
  obtain ⟨e, he⟩ := power ne
  obtain ⟨e, rfl⟩ := Int.exists_eq_neg_ofNat ((zpow_le_one_iff_right₀ one).1 (he ▸ le))
  refine ⟨Ideal.absNorm v.asIdeal ^ e, ?_⟩
  rw [he, _root_.zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_pow, norm_pow]
  exact ⟨mul_inv_cancel₀ (by positivity), by rw [← inv_pow]; gcongr⟩

theorem Geometry.exists_index {z : Adele K} (unit : IsUnit z) (one : z.1 = 1) (int : ∀ v, ‖at_ v z‖ ≤ 1) :
    ∃ D : ℕ, D = exp (-LogIdeleNorm z) ∧ ∀ v : Place K, ‖(D : v.adicCompletion K)‖ ≤ ‖at_ v z‖ := by
  choose d eq le using fun v => exists_local_index (unit.map (at_ v)).ne_zero (int v)
  have fin := (IsPrimitive.of_isUnit (x := fun _ : Unit => z) () unit).finite
  simp only [pi_norm_const] at fin
  refine ⟨∏ v ∈ fin.toFinset, d v, ?_, fun v => ?_⟩
  · rw [Real.exp_neg, exp_logIdeleNorm unit, finprod_eq_prod _ fin]
    exact eq_inv_of_mul_eq_one_left (by simp [one, ← Finset.prod_mul_distrib, eq])
  by_cases h : ‖at_ v z‖ = 1
  · exact h ▸ IsUltrametricDist.norm_natCast_le_one _ _
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (fin.mem_toFinset.2 h)
  grw [hc, Nat.cast_mul, norm_mul, le, IsUltrametricDist.norm_natCast_le_one, mul_one]

theorem Geometry.norm_at_det_le {x : Matrix (Fin n) (Fin n) (Adele K)} (h : IsIntegral x) (v : Place K) :
    ‖at_ v x.det‖ ≤ 1 := by
  rw [det_apply', map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [map_mul, map_intCast, map_prod, norm_mul, norm_prod]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (by positivity)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h v _ _)

theorem exists_mem_ball_of_integral {r : G K n} (int : IsIntegral r.val) (one : displacement r = 0) :
    ∃ D > (0 : ℕ), D = exp (degree r) ∧ r ∈ ball K n D := by
  have det : r.val.det.1 = 1 := by
    have h := (RingHom.fst (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).map_det r.val
    rwa [show (RingHom.fst (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).mapMatrix r.val = 1 from Matrix.ext (entry_of_displacement one),
      det_one] at h
  obtain ⟨D, eq, le⟩ := exists_index (isUnits_det_units r) det (norm_at_det_le int)
  have pos : 0 < D := Nat.cast_pos.1 ((exp_pos _).trans_eq eq.symm)
  have big : (1 : ℝ) ≤ D := mod_cast pos
  refine ⟨D, pos, degree_eq_neg_logIdeleNorm_det r ▸ eq, ⟨int.nsmul D, by linarith [archNorm_le_displacement r]⟩, fun v i j => ?_,
    by linarith [archNorm_le_displacement r⁻¹, displacement_inv_le (g := r) (by linarith)]⟩
  have adj : r.val.det * (r⁻¹).val i j = r.val.adjugate i j := by
    rw [← Units.mul_inv_cancel_right r.val.adjugate r, adjugate_mul, smul_one_mul]; rfl
  grw [Matrix.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul, le, ← norm_mul, ← map_mul, adj, adjugate_apply]
  refine norm_at_det_le (fun v a b => ?_) v
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [int v a b]

end FontaineMazurTheory.Automorphy
