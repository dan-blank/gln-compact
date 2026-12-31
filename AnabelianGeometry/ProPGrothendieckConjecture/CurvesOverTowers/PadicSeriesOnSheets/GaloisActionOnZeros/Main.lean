import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.NormalSubgroupFixingZero

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem exists_algebraic_point_sum_eq_zero (z : ℂ_[p]) {I : Type} [Fintype I] {F : I → ℂ_[p] → ℂ_[p]} (an : ∀ i, AnalyticAt ℂ_[p] (F i) z) {S : Set (I → ℂ_[p])} (U : OpenSubgroup (padicAbsGaloisGroup p)) (h : ∀ σ ∈ U, ∀ w ∈ S, ∑ i, w i * F i (σ • z) = 0)
    {P : ℂ_[p] → Prop} (k : ∀ᶠ y in 𝓝 z, P y) : ∃ a : Qb p, P a ∧ ∀ w ∈ S, ∑ i, w i * F i a = 0 := by
  have on : (1 : padicAbsGaloisGroup p) • z = z := instMulSemiringActionAbsGaloisPadicComplex.one_smul z
  by_cases c : ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, σ • z = z
  · obtain ⟨V, v⟩ := exists_openSubgroup_of_eventually_nhds_one₂ c
    obtain ⟨a, rfl⟩ := axSenTateInvariants_holds p V z v
    exact ⟨a, k.self_of_nhds, on ▸ h 1 (one_mem _)⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] S
  have : ∀ j, ∀ᶠ y in 𝓝 z, ∑ i, f j i * F i y = 0 := fun j => (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (an i)).frequently_zero_iff_eventually_zero.1 (frequently_nhdsWithin_iff.2
    (((continuous_padicAbsGalois_orbit z).tendsto' 1 z on).frequently (((not_eventually.1 c).and_eventually (U.isOpen.mem_nhds U.one_mem)).mono fun σ o => ⟨h σ o.2 _ (f1 j), o.1⟩)))
  refine (exists_algebraic_of_eventually_nhds z (k.and (eventually_all.2 this))).imp fun a o => ⟨o.1, fun w m => ?_⟩
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2.ge (Submodule.subset_span m))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, o.2, mul_zero, Finset.sum_const_zero]
theorem sum_mul_series_theta_eq_char_mul_sum_conj (hp : p ≠ 2) {X : ClosedCurveField p} {A : CurveWithCusps X} {t V ρ b} {I : Type} [Fintype I] {e : I → X.Au → ℤ_[p]} {φ : I → ℕ → ℂ_[p]} (al : A.AllClassesExpandOnSheet t V ρ b) (u : ∀ i, A.Lo t V ρ b (e i) 0 (φ i)) :
    HyperbolicCurves.HoldsNearIdentity₃ X fun s => A.NormalisesGroupAndCusps s ∧ ∀ w w' : I → ℂ_[p], (∀ x ∈ A.J, ∑ i, w' i * zC p (e i x) = ∑ i, w i * zC p (e i (s * x * s⁻¹))) → ∀ z, ‖z‖ ≤ ‖ρ‖ →
      ∑ i, w' i * ser (CurvesOverTowers.th (φ i)) z = zC p (X.χ s) * ∑ i, w i * (X.res s)⁻¹ • ser (CurvesOverTowers.th (φ i)) (X.res s • z) := by
  refine nearOne_mono (nearOne_inter (nearOne_inter (levelsRanksParameters_holds p X hp A).2.2.1 ((levelsRanksParameters_holds p X hp A).2.2.2.1 V al.1.2.2.2.1.2.1.1.1).2) (R' := (· ∈ X.PointwiseFixingSubgroup {t, b, X.c ρ})) ⟨_, Set.toFinite _, fun _ => id⟩) ?_
  rintro s ⟨⟨n, a, j, v⟩, f⟩
  refine ⟨n, fun w w' h z l => ?_⟩
  have r : X.res (a * s) = X.res s := by rw [map_mul, res_eq_one_of_mem_J j, one_mul]
  have f' := mem_Fx_iff_forall_apply_eq.1 (inv_mem (mul_mem (show a ∈ X.PointwiseFixingSubgroup {t, b, X.c ρ} from mem_Fx_iff_forall_apply_eq.2 (by
    rintro _ (rfl | rfl | rfl)
    exacts [mem_Fx_iff_forall_apply_eq.1 (al.1.2.1 j) _ rfl, al.1.2.2.2.1.2.2.1 a j, mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 j) _ ⟨_, rfl⟩])) f))
  have k := fun i => l2_nat hp (u i) (normalizes_inv (normalizes_mul₂ (normalizes_of_mem_group j) n))
  rw [f' t (by simp), f' b (by simp), inv_smul_eq_iff.2 v.symm, show X.res (a * s)⁻¹ ρ = ρ from X.c.injective ((c_res_eq_apply_c _ ρ).trans (f' _ (by simp))), map_inv X.res, r, map_inv X.χ, show X.χ (a * s) = X.χ s from congrArg padicCyclotomicChar r] at k
  have := sum_mul_series_theta_eq_zero_of_sum_class_eq_zero hp (e := Sum.elim e _) (φ := Sum.elim φ _) (w := Sum.elim w' fun i => -(zC p (X.χ s) * w i)) al (Sum.rec u k) (fun x m => by
    rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine (h x m).trans (Finset.sum_congr rfl fun i _ => ?_)
    have q : cj ℤ_[p] (a * s)⁻¹ (e i) x = e i (s * x * s⁻¹) := (congrArg (e i) (by group)).trans (class_conj_eq (u i).2.2.1 j ((n.1 x).2 m))
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, q, neg_mul, neg_neg]
    rw [mul_right_comm, ← map_mul, Units.mul_inv_cancel_left, mul_comm]) l
  rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at this
  rw [Finset.mul_sum]
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [galois_smul_series_theta (norm_pos_iff.2 al.1.2.2.2.1.1) (u i).1 ((norm_padicAbsGalois_smul _ z).trans_le l), ← padicGalois_mul_smul, inv_mul_cancel, show (1 : padicAbsGaloisGroup p) • z = z from instMulSemiringActionAbsGaloisPadicComplex.one_smul z]
  simp only [Sum.elim_inr, neg_mul, neg_neg, mul_assoc]
end ProPGrothendieck.CurvesOverTowers
