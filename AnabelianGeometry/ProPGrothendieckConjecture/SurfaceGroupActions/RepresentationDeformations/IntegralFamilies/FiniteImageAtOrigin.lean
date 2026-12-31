import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.StableLattice
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.OpenSubgroupsSurfaceGroups
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.LinearUniqueness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {σ n : Type} [Fintype n] [DecidableEq n] {Y : Fr p} (T : Y.F →ₗ[ℂ_[p]] Y.F)
omit [DecidableEq n] in
theorem in_co (A B : Matrix n n ℂ_[p]) (t : σ → ℂ_[p]) (D : Matrix n n (PS p σ)) (k l) (I : σ →₀ ℕ) :
    (A.map C * D.map (rescale t) * B.map C : Matrix n n (PS p σ)) k l I = ∑ j, ∑ i, (A k i * B j l * I.prod fun s m => t s ^ m) * D i j I := by
  show coeff I ((A.map C * D.map (rescale t) * B.map C : Matrix n n (PS p σ)) k l) = ∑ j, ∑ i, _ * coeff I (D i j)
  simp only [mul_apply, map_apply, map_sum, coeff_mul_C, coeff_C_mul, coeff_rescale, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
theorem in_gen (an : LogarithmConvergenceBounds) (h : ∀ ρ : Y.Q →* Matrix n n (PS p σ), IsIntegralResiduallyTrivial ρ → HasFiniteImageAtOrigin ρ → IsInnerUpToScalar ρ (cw T ρ)) (R : Y.Q →* Matrix n n (PS p σ))
    (c : ∀ k l I, (Continuous fun q => R q k l I) ∧ ∀ q, ‖R q k l I‖ ≤ 1) (f : HasFiniteImageAtOrigin R) : IsInnerUpToScalar R (cw T R) := by
  obtain ⟨P, u⟩ := in_tr an ((constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p]).toMonoidHom.comp R) f
  obtain ⟨M, m⟩ := (Set.finite_range fun x : n × n × n × n => ‖P⁻¹.1 x.1 x.2.1 * P.1 x.2.2.1 x.2.2.2‖).bddAbove
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt ℂ_[p] (inv_pos.2 (lt_max_of_lt_left zero_lt_one : 0 < max 1 M))
  have t2 : ‖t‖ ≤ 1 := t1.le.trans (inv_le_one_of_one_le₀ (le_max_left _ _))
  obtain ⟨φ, e⟩ : ∃ φ : GL n ℂ_[p] → ℂ_[p] → Matrix n n (PS p σ) →+* Matrix n n (PS p σ), ∀ P t D, φ P t D = P⁻¹.1.map C * D.map (rescale fun _ => t) * P.1.map C :=
    ⟨fun P t => (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (GeneralLinearGroup.map (C : ℂ_[p] →+* PS p σ) P⁻¹))).comp (rescale fun _ => t).mapMatrix, fun _ _ _ => rfl⟩
  have v : ∀ q k l, φ P t (R q) k l 0 = (P⁻¹.1 * (R q).map constantCoeff * P.1) k l := fun q k l => by
    simp only [e, in_co, mul_apply, Finset.sum_mul, Finsupp.prod_zero_index, mul_one]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  have o : ∀ k l, (1 : Matrix n n (PS p σ)) k l 0 = (1 : Matrix n n ℂ_[p]) k l := fun k l => congrFun₂ (map_one (constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p])) k l
  refine (h ((φ P t).toMonoidHom.comp R) (fun k l I => ⟨?b, fun q => ⟨?c, (congrArg norm (congrArg₂ (· - ·) (v q k l) (o k l))).trans_lt (u q k l)⟩⟩) fun k l => ?d).elim fun s z => ?a
  rotate_right
  · obtain ⟨Z, s0, z⟩ := z
    have b : ∀ D, φ P⁻¹ t⁻¹ (φ P t D) = D := fun D => by
      have : ∀ A : Matrix n n ℂ_[p], (A.map C).map (rescale fun _ : σ => t⁻¹) = A.map C := fun A => Matrix.ext fun i j => MvPowerSeries.ext fun I => by
        classical
        simp only [map_apply, coeff_rescale, coeff_C]; split_ifs with y <;> simp [y]
      rw [e, e, Matrix.map_mul, Matrix.map_mul, this, this, map_map, ← RingHom.coe_comp, ← rescale_mul, show _ * _ = (1 : σ → ℂ_[p]) from
        funext fun _ => mul_inv_cancel₀ (norm_pos_iff.1 t0), rescale_one, inv_inv, ← mul_assoc, ← mul_assoc, mul_assoc _ (P.1.map C), ← Matrix.map_mul]
      simp
    refine ⟨rescale (fun _ => t⁻¹) s, φ P⁻¹ t⁻¹ Z, fun y => s0 ?_, fun q => ?_⟩
    · simpa [rescale_rescale, show (fun _ : σ => t⁻¹) * (fun _ => t) = 1 from funext fun _ => inv_mul_cancel₀ (norm_pos_iff.1 t0)] using congrArg (rescale fun _ => t) y
    have w : cw T ((φ P t).toMonoidHom.comp R) q = φ P t (cw T R q) := Matrix.ext fun k l => funext fun I => by
      show T (fun y => φ P t (R y) k l I) q = _
      simp only [e, in_co]
      rw [show (fun y => ∑ j, ∑ i, _ * R y i j I) = ∑ j, ∑ i, (P⁻¹.1 k i * P.1 j l * I.prod fun _ m => t ^ m) • fun y => R y i j I from
        funext fun y => by simp only [Finset.sum_apply]; rfl]
      simp only [map_sum, map_smul, Finset.sum_apply]; rfl
    have := congrArg (φ P⁻¹ t⁻¹) (z q)
    rw [w, map_sub, map_mul, map_mul, show φ _ _ (MonoidHom.comp _ R q) = _ from b (R q), e, Matrix.map_smul' _ _ _ (map_mul _), mul_smul_comm, smul_mul_assoc, ← e, b] at this
    exact this
  · show Continuous fun q => φ P t (R q) k l I
    simp only [e, in_co]
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => (c i j I).1.const_mul _
  · show ‖φ P t (R q) k l I‖ ≤ 1
    obtain rfl | y := eq_or_ne I 0
    · rw [v, ← sub_add_cancel (_ * P.1) 1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u q k l).le (by rw [one_apply]; split_ifs <;> simp))
    rw [e, in_co]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum, norm_pow]
    exact mul_le_one₀ ((mul_le_mul ((m ⟨(k, i, j, l), rfl⟩).trans (le_max_right 1 M)) ((pow_le_of_le_one t0.le t2 (mt (Finsupp.degree_eq_zero_iff I).1 y)).trans t1.le)
      (by positivity) (by positivity)).trans mul_inv_le_one) (norm_nonneg _) ((c i j I).2 q)
  · exact (funext (v · k l) : _ = _) ▸ (((IsLocallyConstant.iff_eventually_eq fun q => (R q).map constantCoeff).2 fun q => (Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun j => (f i j).eventually_eq q).mono fun _ => Matrix.ext).comp fun A => (P⁻¹.1 * A * P.1) k l :)
end ProPGrothendieck.SurfaceGroupOuterActions.M
