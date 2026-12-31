import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Steps.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.ConjugatingElement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup

namespace ProPGrothendieck.SO.N
open AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier Filter
open ProPGrothendieck.SO.U (Og)
variable (sm : ForallSurfaceGroups fun p _ Y => ∀ k : MulAut Y.Q, Continuous k → ∃ n ≠ (0 : ℕ), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (k ^ n)) (s1 : S1)
include sm s1
theorem sl_ex {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {s : MulAut Y.Q} {u} (hm : HasMultiplier₂ s u) (nu : ¬ IsOfFinOrder u) {x q} {N : ℕ} (N0 : N ≠ 0) (h : (s ^ N) x ∈ Cyc (q * x * q⁻¹)) : ExponentIsMultiplier s u x := by
  obtain rfl | x1 := eq_or_ne x 1
  · exact ⟨1, one_ne_zero, 1, 1, continuous_const, rfl, by simp⟩
  have pr := C.proP_surfaceGroup Y
  have cN := C.continuous_coe_pow hm.1 N
  obtain ⟨c, m, xc⟩ := (malnormal_main p Y.Q Y.g _ _ pr (isProPSurfaceGroup_surfaceSystem_top Y.sf)).1 x x1
  have e := cyc_conj_eq_cyc_conj q⁻¹ (maxCyc_eq_of_common_element (maxCyc_conj_of_maxCyc q m) (n_im cN m) (by simpa using x1) (cyc_le_cyc_of_mem (conj_mem_cyc_conj_of_mem₂ q xc) h) (map_mem_cyc_map (s ^ N).toMonoidHom cN xc))
  rw [show q⁻¹ * (q * c * q⁻¹) * q⁻¹⁻¹ = c by group] at e
  obtain ⟨v, a⟩ := exists_padicPower_of_mem_cyc pr (e.le (M.self_mem_cyc₆ _))
  obtain ⟨v', b⟩ := exists_padicPower_of_mem_cyc pr (e.ge (M.self_mem_cyc₆ _))
  lift v to ℤ_[p]ˣ using .of_mul_eq_one _ (n_inj m.1 (padicPower_trans a b) (padicPower_one_self a))
  have hk : HasMultiplier₂ (conj q⁻¹ * s ^ N) (u ^ N) := by simpa using C.multiplier_Hm_mul (C.hasMultiplier_conj_one q⁻¹) (C.hasMultiplier_pow hm N)
  obtain ⟨r, r0, z⟩ := isOfFinOrder_iff_pow_eq_one.1 (s0_holds p Y _ _ v c m.1 hk a (or_iff_not_imp_right.2 fun o => by
    obtain ⟨i, i0, z⟩ := isOfFinOrder_iff_pow_eq_one.1 (not_not.1 o)
    obtain ⟨j, j0, t⟩ := sm p Y _ (C.continuous_coe_pow hk.1 i)
    rw [div_pow, div_eq_one, pow_right_comm] at z
    refine s1 p Y _ ((v ^ i) ^ j) c t (by rw [pow_right_comm (v ^ i), z]; exact C.hasMultiplier_pow (C.hasMultiplier_pow hk i) j) (fun f => nu (((z ▸ (f.of_pow j0).pow :  IsOfFinOrder ((u ^ N) ^ i)).of_pow i0.ne').of_pow N0)) (padicPower_mulAut_pow (C.continuous_coe_pow hk.1 i) (padicPower_mulAut_pow hk.1 a i) j)))
  rw [div_pow, div_eq_one] at z
  obtain ⟨f, w⟩ := exists_conj_compatible_pow (s := s ^ N) (ι := .id _) (s' := conj q⁻¹ * s ^ N) ⟨q, by simp [mul_assoc]⟩ r
  refine ⟨N * r, mul_ne_zero N0 r0.ne', f, ?_⟩
  rw [pow_mul, pow_mul, ← z, show ((s ^ N) ^ r) x = _ from w x]
  simpa [mul_assoc] using as_ex pr (_ ^ r : MulAut Y.Q).toMonoidHom (C.continuous_coe_pow hk.1 r) (padicPower_mulAut_pow hk.1 a r) xc
theorem finiteOrbits_s1_holds : FiniteOrbits₃.S1 := by
  intro p _ Y E _ _ _ α c _
  obtain ⟨I, h⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  choose u hu using fun e => U.exists_hasMultiplier_of_continuous h (c.comp (Continuous.prodMk_right e))
  by_cases f : ∀ e, IsOfFinOrder (u e)
  · let μ : E →* ℤ_[p]ˣ := .mk' u fun a b => Units.ext (multiplier_unique₂ (C.multiplier_Hm_mul (hu a) (hu b)) ((SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 (map_mul α a b ▸ (hu (a * b)).2)))
    have k := (SurfaceGroupFreeCover.continuous_padicInt_toZMod p).comp (Units.continuous_val.comp (W.continuous_multiplier (u := μ) c hu))
    exact .inl ((((IsLocallyConstant.iff_continuous _).2 k).eventually_eq 1).mono fun e z => U.padicInt_unit_eq_one_of_isOfFinOrder_of_toZMod Y.odd (f e) (z.trans (by simp)) ▸ hu e)
  obtain ⟨e, n⟩ := not_forall.1 f
  have ex : ∀ x, FiniteOrbits₃.HasFiniteCyclicOrbit α x → ExponentIsMultiplier (α e) (u e) x := fun x o => by
    obtain ⟨s, s1', s2, s3⟩ := mem_nhds_iff.1 o
    obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
    have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    obtain ⟨q, w⟩ := s1' (v (V.toSubgroup.pow_index_mem e))
    exact sl_ex sm s1 (hu e) n Subgroup.index_ne_zero_of_finite (map_pow α e _ ▸ w)
  exact .inr fun x y a b => multiplierLinesOrthogonal_holds p Y _ _ (hu e) n x y (ex x a) (ex y b)
omit sm s1 in
theorem exists_pow_small_automorphism (au : S.CompactAutomorphismMultiplier) : ForallSurfaceGroups fun p _ Y => ∀ k : MulAut Y.Q, Continuous k → ∃ n ≠ (0 : ℕ), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (k ^ n) := fun p _ Y k c => by
  obtain ⟨-, C, _, _, _, L, J, -, U, -, lift, -, -, -, -, -, -, hU⟩ := au p Y
  obtain ⟨e, rfl⟩ := lift k c
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  obtain ⟨n, a, -, b⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite e
  exact ⟨n, a.ne', by simpa using hU 1 _ b⟩
end ProPGrothendieck.SO.N
