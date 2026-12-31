import GaussianModel.SteinbergRankThree.Automorphic.Defs
import GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import GaussianModel.RankTwo.Lattices.PrimeSums

noncomputable section

namespace SteinbergRankThree.Analysis

open Filter Topology Finset ComplexConjugate MeasureTheory
open Automorphic (mem_primes weight_pos pnorm_pos two_le_pnorm)

variable {F V V' : Type} [Field F] [NumberField F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

def mertensSum (g : Place F → V) (x : ℝ) : V := ∑ v ∈ primes F x, (Real.log (pnorm v) / pnorm v) • g v

section General

variable {g h : Place F → V} {m n : V}

theorem hasMean_iff : HasMean g m ↔ Tendsto (fun x => (Real.log x)⁻¹ • mertensSum g x) atTop (𝓝 m) := .rfl

theorem mertensSum_sub (g : Place F → V) {y x : ℝ} (l : y ≤ x) :
    mertensSum g x - mertensSum g y = ∑ v ∈ primes F x with y < pnorm v, (Real.log (pnorm v) / pnorm v) • g v := by
  rw [sub_eq_iff_eq_add, mertensSum, ← sum_filter_add_sum_filter_not _ fun v : Place F => y < pnorm v]
  exact congrArg _ (sum_congr (by ext; simp only [mem_filter, mem_primes]; grind) fun _ _ => rfl)

variable (F) in
theorem mertens_first : ∃ C > 0, ∀ x ≥ 1, |∑ v ∈ primes F x, Real.log (pnorm v) / pnorm v - Real.log x| ≤ C :=
  RankTwoForms.Lattices.PrimeSums.mertens (v := id) Function.injective_id (by simp) fun _ _ => mem_primes

theorem hasMean_of_error {C : ℝ} (h : ∀ᶠ x in atTop, ‖mertensSum g x - Real.log x • m‖ ≤ C) : HasMean g m := by
  refine tendsto_sub_nhds_zero_iff.1 ((Real.tendsto_log_atTop.inv_tendsto_atTop.zero_smul_isBoundedUnder_le
    (g := fun x => mertensSum g x - Real.log x • m) ⟨C, h⟩).congr' ?_)
  filter_upwards [eventually_gt_atTop 1] with x l
  simp [smul_sub, (Real.log_pos l).ne', mertensSum]

theorem hasMean_const (m : V) : HasMean (fun _ : Place F => m) m := by
  obtain ⟨C, -, h⟩ := mertens_first F
  refine hasMean_of_error (C := C * ‖m‖) ((eventually_ge_atTop 1).mono fun x l => ?_)
  grw [mertensSum, ← sum_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, h x l]

theorem hasMean_of_summable (s : Summable fun v => Real.log (pnorm v) / pnorm v * ‖g v‖) : HasMean g 0 :=
  hasMean_of_error (.of_forall fun x => le_trans (by
    rw [smul_zero, sub_zero]
    exact norm_sum_le_of_le _ fun v _ => (norm_smul_of_nonneg (weight_pos v).le _).le) (s.sum_le_tsum (primes F x) fun _ _ => by positivity))

variable (F) in
theorem summable_weight_higher : Summable fun v : Place F => if (pnorm v).Prime then 0 else Real.log (pnorm v) / pnorm v := by
  obtain ⟨C, -, a⟩ := mertens_first F
  obtain ⟨D, -, b⟩ := RankTwoForms.Lattices.PrimeSums.mertens (v := Subtype.val (p := fun v : Place F => (pnorm v).Prime)) Subtype.val_injective
    (Set.finite_empty.subset fun v h => h.2 ⟨⟨v, h.1⟩, rfl⟩) (S := fun x => (primes F x).subtype _) fun _ _ => mem_subtype.trans mem_primes
  refine summable_of_sum_le (c := C + D) (fun _ => by dsimp; positivity) fun P => ?_
  obtain ⟨x, l, k⟩ := ((eventually_ge_atTop 1).and (P.eventually_all.2 fun v _ => eventually_ge_atTop (pnorm v : ℝ))).exists
  have b := (abs_le.1 (b x l)).1
  erw [sum_subtype_eq_sum_filter fun v : Place F => Real.log (pnorm v) / pnorm v] at b
  grw [sum_le_sum_of_subset_of_nonneg (t := primes F x) (fun v m => mem_primes.2 (k v m)) fun _ _ _ => by positivity, sum_ite, sum_const_zero]
  linarith [(abs_le.1 (a x l)).2, sum_filter_add_sum_filter_not (primes F x) (fun v => (pnorm v).Prime) fun v => Real.log (pnorm v) / pnorm v]

namespace HasMean

theorem unique (a : HasMean g m) (b : HasMean g n) : m = n := tendsto_nhds_unique a b

theorem of_eq (a : HasMean g m) (e : ∀ v, g v = h v) (k : m = n) : HasMean h n := k ▸ funext e ▸ a

theorem add (a : HasMean g m) (b : HasMean h n) : HasMean (fun v => g v + h v) (m + n) := by
  simpa only [HasMean, smul_add, sum_add_distrib] using Tendsto.add a b

theorem map (a : HasMean g m) (L : V →L[ℝ] V') : HasMean (fun v => L (g v)) (L m) :=
  ((L.continuous.tendsto m).comp a).congr fun _ => by simp

theorem neg (a : HasMean g m) : HasMean (fun v => -g v) (-m) := by simpa using a.map (-ContinuousLinearMap.id ℝ V)

theorem sub (a : HasMean g m) (b : HasMean h n) : HasMean (fun v => g v - h v) (m - n) := by simpa only [sub_eq_add_neg] using a.add b.neg

theorem sum {ι : Type} (s : Finset ι) {g : ι → Place F → V} {m : ι → V} (a : ∀ i ∈ s, HasMean (g i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, g i v) (∑ i ∈ s, m i) :=
  (tendsto_finsetSum s a).congr fun _ => by simp only [smul_sum]; exact sum_comm

theorem const_mul {𝕜 : Type} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] {g : Place F → 𝕜} {m} (a : HasMean g m) (c : 𝕜) :
    HasMean (fun v => c * g v) (c * m) := a.map (.mul ℝ 𝕜 c)

theorem re {g : Place F → ℂ} {m} (a : HasMean g m) : HasMean (fun v => (g v).re) m.re := a.map Complex.reCLM

theorem star {g : Place F → ℂ} {m} (a : HasMean g m) : HasMean (fun v => conj (g v)) (conj m) := a.map Complex.conjCLE.toContinuousLinearMap

theorem ofReal {g : Place F → ℝ} {m} (a : HasMean g m) : HasMean (fun v => (g v : ℂ)) m := a.map Complex.ofRealCLM

theorem congr (a : HasMean g m) (e : ∀ᶠ v in cofinite, g v = h v) : HasMean h m :=
  (a.add (hasMean_of_summable (g := h - g) (summable_zero.congr_cofinite (e.mono fun v e => by simp [e])))).of_eq (by simp) (by simp)

theorem le {g h : Place F → ℝ} {m n} (a : HasMean g m) (b : HasMean h n) (l : ∀ᶠ v in cofinite, g v ≤ h v) : m ≤ n := by
  refine le_of_tendsto_of_tendsto a (b.congr (l.mono fun v l => (max_eq_right l).symm)) ((eventually_ge_atTop 1).mono fun x l => ?_)
  have := Real.log_nonneg l
  dsimp only; gcongr; exact le_max_left ..

end HasMean

theorem hasMean_of_approx (a : ∀ ε > (0 : ℝ), ∃ (h : Place F → V) (n : V) (e : Place F → ℝ) (r : ℝ), HasMean h n ∧ HasMean e r ∧
    ‖n - m‖ ≤ ε ∧ r ≤ ε ∧ ∀ᶠ v in cofinite, ‖g v - h v‖ ≤ e v) : HasMean g m := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨h, n, e, r, a, b, c, d, l⟩ := a (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 a (ε / 4) (by positivity), eventually_ge_atTop 1,
    Tendsto.eventually_lt_const (u := ε / 2) (by linarith) (b.congr (l.mono fun v l => (max_eq_right l).symm))] with x a o b
  have := Real.log_nonneg o
  refine (dist_triangle4 _ ((Real.log x)⁻¹ • mertensSum h x) n _).trans_lt ((add_lt_add_of_lt_of_le (add_lt_add (lt_of_le_of_lt ?_ b) a)
    ((dist_eq_norm ..).trans_le c)).trans_eq (by ring))
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (by positivity), mertensSum, ← sum_sub_distrib, smul_eq_mul]
  gcongr
  exact norm_sum_le_of_le _ fun v _ => by grw [← smul_sub, norm_smul_of_nonneg (by positivity), smul_eq_mul, ← le_max_left]

theorem hasMean_zero_of_le (a : ∀ ε > (0 : ℝ), ∃ (e : Place F → ℝ) (r : ℝ), HasMean e r ∧ r ≤ ε ∧ ∀ᶠ v in cofinite, ‖g v‖ ≤ e v) : HasMean g 0 :=
  hasMean_of_approx fun ε p => let ⟨e, r, a, b, c⟩ := a ε p; ⟨_, _, e, r, hasMean_const 0, a, by simp [p.le], b, by simpa using c⟩

theorem HasMean.of_norm_le {e : Place F → ℝ} (a : HasMean e 0) (l : ∀ᶠ v in cofinite, ‖g v‖ ≤ e v) : HasMean g 0 :=
  hasMean_zero_of_le fun _ p => ⟨e, 0, a, p.le, l⟩

theorem hasMean_of_tendsto {C : ℝ} (b : ∀ v, ‖g v‖ ≤ C) (t : Tendsto g (Automorphic.degOne F) (𝓝 m)) : HasMean g m := by
  have z : HasMean (fun v : Place F => if (pnorm v).Prime then (0 : ℝ) else 1) 0 :=
    hasMean_of_summable ((summable_weight_higher F).congr fun v => by split_ifs <;> simp)
  refine hasMean_of_approx fun ε p => ⟨_, _, _, _, hasMean_const m, (z.const_mul (C + ‖m‖)).add (hasMean_const ε), by simp [p.le], by simp, ?_⟩
  filter_upwards [Automorphic.eventually_degOne.1 (Metric.tendsto_nhds.1 t ε p)] with v l
  split_ifs with k
  · simpa [dist_eq_norm] using (l k).le
  linarith [norm_sub_le (g v) m, b v]

theorem hasMean_indicator_zero {T : Set (Place F)} (h : ∀ᶠ v : Place F in cofinite, (pnorm v).Prime → v ∉ T) : HasMean (T.indicator 1) (0 : ℝ) :=
  hasMean_of_tendsto (C := 1) (fun v => (norm_indicator_le_norm_self ..).trans (by simp))
    (tendsto_nhds_of_eventually_eq ((Automorphic.eventually_degOne.2 h).mono fun v h => by simp [h]))

theorem HasMean.tendsto_rpow (a : HasMean g m) {b : ℝ} (p : 0 ≤ b) : Tendsto (fun Q => (Real.log Q)⁻¹ • mertensSum g (Q ^ b)) atTop (𝓝 (b • m)) := by
  rcases p.eq_or_lt with rfl | p
  · have : primes F 1 = ∅ := eq_empty_of_forall_notMem fun v m => by linarith [mem_primes.1 m, two_le_pnorm v]
    simp [mertensSum, this]
  refine (((hasMean_iff.1 a).comp (tendsto_rpow_atTop p)).const_smul b).congr' ((eventually_gt_atTop 0).mono fun Q l => ?_)
  simp only [Function.comp, smul_smul, Real.log_rpow l]; congr 1; field_simp

end General

end SteinbergRankThree.Analysis
