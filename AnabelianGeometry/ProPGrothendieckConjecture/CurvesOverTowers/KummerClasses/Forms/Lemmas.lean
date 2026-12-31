import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.FirstCoefficient

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {B : Set (Qb p)} {n : ℕ} {G : Fin n → X.Ω}
def HasSimpleSeparatedZeros (t : X.Ω) (B : Set (Qb p)) (J : Subgroup X.Au) (ω : X.Ω) (P : Qb p → Prop) : Prop := ∀ W ∈ X.PP t Bᶜ, X.ev W ω = 0 → P (X.ev W t) ∧ W.valuation ω = W.valuation (t - X.c (X.ev W t)) ∧
  ∀ U ∈ X.PP t {X.ev W t}, X.ev U ω = 0 → ∃ s ∈ J, s • W = U
theorem formRoots_root {ι : Type} [Fintype ι] {r : ι → X.Au} (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) (g1 : ∀ i, ∀ s ∈ J, s (G i) = G i) (g2 : ∀ W ∈ X.PP t Bᶜ, ∀ i, G i ∈ W)
    {N d} (h : IsNormFormQuotient t r G N d) {a : Fin n → Qb p} {P} (z : HasSimpleSeparatedZeros t B J (∑ i, a i • G i) P) {W} (w : W ∈ X.PP t Bᶜ) (o : X.ev W (∑ i, a i • G i) = 0) (d0 : d.eval (X.ev W t) ≠ 0) : IsSimpleRootOffRoots (normFormEval (.id _) a N) d (X.ev W t) := by
  have e : aeval t (normFormEval (.id _) a N) = aeval t d * ∏ q, r q (∑ i, a i • G i) := by
    have := congrArg (MvPolynomial.eval (X.c ∘ a)) h.2
    rw [MvPolynomial.eval_map] at this
    rw [← eval_map_algebraMap, map_normFormEval, eval_normFormEval]
    refine this.trans ?_
    simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, Algebra.smul_def, ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 (R.1 _)).2, Function.comp_apply, mul_comm (X.c _)]
  obtain ⟨q, a1, a2⟩ := R.2 1 (one_mem _)
  have v : W.valuation (aeval t (normFormEval (.id _) a N)) = W.valuation (t - X.c (X.ev W t)) := by
    rw [e, map_mul, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1).2 ⟨(aeval_mem_and_ev_aeval w.1 w.2.1 d).1, by rwa [(aeval_mem_and_ev_aeval w.1 w.2.1 d).2]⟩, one_mul, map_prod, Finset.prod_eq_single q (fun j _ k => ?_) (by simp), ← (z W w o).2.1]
    · simp only [map_sum, Algebra.smul_def, map_mul, g1 _ (r q) (by simpa using a1), ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 (R.1 _)).2]
    have u := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 j)) w
    have m : r j (∑ i, a i • G i) ∈ W := by simpa only [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv] using (sum_smul_mem_and_eval_sum u.1 a (g2 _ u)).1
    refine (valuation_eq_one_iff_mem_and_ev_ne_zero w.1).2 ⟨m, fun c => k (a2 j ?_)⟩
    obtain ⟨s, s1, s2⟩ := (z W w o).2.2 _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 j)) ⟨w.1, w.2.1, rfl⟩) ((ev_inv_smul_eq_ev_apply (R.1 j) w.1 m).trans c)
    simpa [mul_mem_cancel_right s1] using (rc.2.2.2.2.2.2 W w _ (mul_mem (R.1 j) (re_le rc ft s1)) (by rw [mul_smul, s2, smul_inv_smul])).1
  generalize normFormEval (.id _) a N = f at v
  have f0 : f.eval (X.ev W t) = 0 := by rw [← (aeval_mem_and_ev_aeval w.1 w.2.1 f).2, ev_eq_zero_iff_valuation_lt_one w.1 (aeval_mem_and_ev_aeval w.1 w.2.1 f).1, v]; exact valuation_sub_placeValue_lt_one w.1 w.2.1
  refine ⟨f0, ?_, d0⟩
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 f0
  rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, ← c_eq_algebraMap₂, mul_eq_left₀ ((_root_.map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ rc.1 _)), valuation_eq_one_iff_mem_and_ev_ne_zero w.1, (aeval_mem_and_ev_aeval w.1 w.2.1 g).2] at v
  simpa using v.2
variable {Q : Type} [Group Q] [TopologicalSpace Q]
end ProPGrothendieck.CurvesOverTowers
