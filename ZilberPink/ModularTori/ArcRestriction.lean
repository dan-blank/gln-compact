import Mathlib
import ZilberPink.ModularTori.Defs
import ZilberPink.Modular.Reduction.Arcs
import ZilberPink.Modular.Reduction.RamanujanEquations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularTori.ArcRestriction

open Filter Topology MvPolynomial ZilberPinkModularCurves.P ZilberPinkModular.Z.ArcsAndGenericRelations
open ZilberPinkModularCurves (Qb)
open ZilberPinkModular.Z (AnalyticOnUnitIntervalAlgebra OpenUnitInterval)
open ZilberPinkModular.F (ee)
open ZilberPinkTori (mn HasNonzeroCoords)

noncomputable section

theorem germs {σ : Type} [Fintype σ] (P : σ → ℂ) (I : Finset σ) (hind : AlgebraicIndependent Qb fun i : I => P i)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin Qb (Set.range fun i : I => P i)) (P i))
    (Y : I → ℂ → ℂ) (hY : ∀ i, AnalyticAt ℂ (Y i) 0 ∧ Y i 0 = P i) :
    ∃ g : IntermediateField.adjoin Qb (Set.range P) → ℂ → ℂ, (∀ f, AnalyticAt ℂ (g f) 0 ∧ g f 0 = f) ∧
      (∀ (i : I) (f : IntermediateField.adjoin Qb (Set.range P)), (f : ℂ) = P i → g f =ᶠ[𝓝 0] Y i) ∧
      ∀ (κ : Type) (v : κ → IntermediateField.adjoin Qb (Set.range P)) (F : MvPolynomial κ Qb),
        aeval (fun k => (v k : ℂ)) F = 0 → ∀ᶠ u in 𝓝 0, aeval (fun k => g (v k) u) F = 0 := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨φ, h1, h2, h3⟩ := base_map Qb (fun j => P (e j)) Finset.univ
    (hind.comp (fun j : (Finset.univ : Finset (Fin (Fintype.card I))) => e j) (e.injective.comp Subtype.val_injective))
    (fun j => JInvariantLift.mkO (Y (e j)) (hY _).1) fun j => (hY _).2
  have hs : (fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))) = Set.range fun i : I => P i := by
    rw [Finset.coe_univ, Set.image_univ]
    exact e.surjective.range_comp fun i : I => P i
  rw [← hs] at halg
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range P) fun z ⟨i, hi⟩ => hi ▸ (halg i).isIntegral
  obtain ⟨η, k1, k2⟩ := ext_field (IntermediateField.adjoin _ (Set.range P)) φ h1
  have hle : IntermediateField.adjoin Qb (Set.range P) ≤ (IntermediateField.adjoin (IntermediateField.adjoin Qb
      ((fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))))) (Set.range P)).restrictScalars Qb :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
  let θ : IntermediateField.adjoin Qb (Set.range P) →+* O := η.comp (IntermediateField.inclusion hle).toRingHom
  choose g g1 g2 using fun f => (θ f).2
  refine ⟨g, fun f => ⟨g1 f, (congrArg Germ.value (g2 f)).trans (k1 _)⟩, fun i f hf => ?_, fun κ v F hF => ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective i
    have h4 : θ f = _ := ((congrArg η (Subtype.ext hf)).trans (k2 _)).trans (h2 ⟨j, Finset.mem_univ j⟩)
    exact Germ.coe_eq.1 ((g2 f).trans (congrArg Subtype.val h4))
  · have h4 : eval₂ (algebraMap Qb _) v F = 0 := Subtype.ext ((comp_aeval_apply v (IntermediateField.val _) F).trans hF)
    have h5 := eval₂_comp_left (O.subtype.comp θ) (algebraMap Qb _) v F
    rw [h4, map_zero] at h5
    refine Germ.coe_eq.1 ((germ_aeval _ F).trans (Eq.trans ?_ h5.symm))
    congr 1
    · exact RingHom.ext fun c => congrArg Subtype.val ((k2 _).trans (h3 c)).symm
    · exact funext fun k => g2 _

theorem chain {κ : Type} [Fintype κ] (H : κ → ℂ → ℂ) (H' : κ → ℂ) (h : ∀ k, HasDerivAt (H k) (H' k) 0)
    (F : MvPolynomial κ Qb) :
    HasDerivAt (fun u => aeval (fun k => H k u) F) (∑ k, aeval (fun k => H k 0) (pderiv k F) * H' k) 0 := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) (algebraMap Qb ℂ c)
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

theorem lift (φ H : ℂ → ℂ) (p : ℂ) (h1 : AnalyticAt ℂ φ p) (h2 : deriv φ p ≠ 0) (h3 : AnalyticAt ℂ H 0)
    (h4 : H 0 = φ p) : ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p ∧ ∀ᶠ u in 𝓝 0, φ (Z u) = H u :=
  ⟨_, (h1.analyticAt_localInverse h2).comp_of_eq h3 h4, by
    rw [Function.comp, h4]; exact HasStrictFDerivAt.localInverse_apply_image ..,
    (h4 ▸ h3.continuousAt.tendsto).eventually (h1.hasStrictDerivAt.eventually_right_inverse h2)⟩

theorem analyticAt_jC {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ ZilberPinkModular.modularJComplex z := by
  simpa [Function.comp_def] using (shift_analytic hz).comp_of_eq (f := fun w => w - z) (x := z)
    (analyticAt_id.sub analyticAt_const) (by simp)

theorem isAlgebraic_jC_of_deriv_eq_zero {z : ℂ} (hz : 0 < z.im) (h : deriv ZilberPinkModular.modularJComplex z = 0) : IsAlgebraic ℚ (ZilberPinkModular.modularJComplex z) := by
  obtain ⟨-, r2, r3⟩ := ZilberPinkModular.Z.ramanujan_differential_equations ⟨z, hz⟩
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  rw [Derivative.normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ hπ] at r2 r3
  have d4 := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₄ ⟨z, hz⟩)).hasDerivAt
  have d6 := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₆ ⟨z, hz⟩)).hasDerivAt
  have hne := ZilberPinkModular.Z.RamanujanDifferentialEquations.E4_cube_sub_E6_sq_ne_zero ⟨z, hz⟩
  have d := ((((d4.fun_pow 3).const_mul 1728).fun_div ((d4.fun_pow 3).fun_sub (d6.fun_pow 2)) (by
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using hne)).congr_of_eventuallyEq (f₁ := ZilberPinkModular.modularJComplex) (by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w (hw : 0 < w.im)
      simp [ZilberPinkModular.modularJComplex, hw, ZilberPinkModular.Z.RamanujanDifferentialEquations.jF_eq_E4_cube_div, UpperHalfPlane.ofComplex_apply_of_im_pos hw])).deriv
  rw [r2, r3] at d
  replace d := (div_eq_zero_iff.1 (d.symm.trans h)).resolve_right (by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using hne)
  simp only [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz] at d
  rw [ZilberPinkModular.modularJComplex, dif_pos hz, ZilberPinkModular.Z.RamanujanDifferentialEquations.jF_eq_E4_cube_div]
  generalize ModularForm.E₄ ⟨z, hz⟩ = Q at d hne ⊢
  generalize ModularForm.E₆ ⟨z, hz⟩ = R at d hne ⊢
  have h1 : 2 * Real.pi * Complex.I * (Q ^ 3 - R ^ 2) * (Q ^ 2 * R) = 0 := by
    push_cast at d
    linear_combination (-1 / 1728) * d
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero hπ hne)) with h2 | h2
  · simpa [pow_eq_zero_iff two_ne_zero |>.1 h2] using isAlgebraic_zero
  · rw [h2, zero_pow two_ne_zero, sub_zero] at hne ⊢
    rw [mul_div_cancel_right₀ _ hne]
    exact isAlgebraic_nat 1728

theorem mem_ball {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ((δ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (mul_pos hδ ht.1).le]
  exact mul_lt_of_lt_one_right hδ ht.2

def arc {δ : ℝ} (hδ : 0 < δ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 δ)) : AnalyticOnUnitIntervalAlgebra :=
  ⟨fun t => f ((δ * t : ℝ) : ℂ), fun t => f ((δ * t : ℝ) : ℂ), fun t ht =>
    AnalyticAt.comp (g := f) (f := fun t : ℝ => ((δ * t : ℝ) : ℂ)) (hf _ (mem_ball hδ ht)).restrictScalars
      ((Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)), fun _ => rfl⟩

theorem arc_iff {δ : ℝ} (hδ : 0 < δ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 δ)) (c : ℂ) :
    (∀ t : OpenUnitInterval, f ((δ * t : ℝ) : ℂ) = c) ↔ ∀ᶠ u in 𝓝 0, f u = c := by
  refine ⟨fun h => ((hf 0 (Metric.mem_ball_self hδ)).frequently_eq_iff_eventually_eq analyticAt_const).1 ?_,
    fun h t => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hδ) h (mem_ball hδ t.2)⟩
  have h1 : Tendsto (fun t : ℝ => ((δ * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.2 (mul_pos hδ ht).ne'⟩
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using h ⟨t, ht⟩

end

end ModularTori.ArcRestriction
