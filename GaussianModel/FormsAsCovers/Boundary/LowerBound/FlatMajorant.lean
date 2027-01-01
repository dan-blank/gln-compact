import GaussianModel.FormsAsCovers.Boundary.LowerBound.EndpointUnits
import GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import GaussianModel.AllRanks.TestFunctions.Families
import GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks Grand.Limit FormsAsCovers.Graph MeasureTheory Filter Topology Finset
variable {n M : ℕ} {c : Chain n} {s y y' : ℝ} {φ ψ : Test (Fin n) ℝ} {g : GL (Fin n) ℝ} {x : Fin n → 𝔸}

def up : GL (Fin n) ℝ →* GL (Fin n) 𝔸 := .mk' (joinGL · 1) fun _ _ => by simp [joinGL_mul]

@[fun_prop] theorem continuous_up : Continuous (up (n := n)) := continuous_joinGL continuous_id continuous_const

open Matrix in
theorem up_mulVec (g : GL (Fin n) ℝ) (x) : (up g).1 *ᵥ x = fun i => ((g.1 *ᵥ fun j => (x j).1) i, (x i).2) :=
  (joinGL_mulVec g 1 x).trans (by rw [Units.val_one, one_mulVec]; rfl)

theorem level_up (h : φ.level ∣ M) : (up g • φ).level ∣ M := (Test.level_act_dvd (by simp [up]) φ).trans h

def Early (c : Chain n) (s : ℝ) (M : ℕ) (y : ℝ) : Prop := ∀ f : Test (Fin n) ℝ, f.level ∣ M → (∀ x, 0 ≤ f x) → f 0 * y ≤ c.upto s f

theorem upto_mono {a b} (p : ∀ x, 0 ≤ φ x) (l : a ≤ b) : c.upto a φ ≤ c.upto b φ := sub_nonneg.1 (c.upto_sub l φ ▸ integral_nonneg p)

theorem Early.level (h : Early c s 1 y) (z : M ≠ 0) (le : c.fwd.scale M s ≤ s) : Early c s M (y - c.anomaly M) := fun f l p => by
  have z' : (M : ℚ) ≠ 0 := mod_cast z
  have q (x) : 0 ≤ shrink M f x := shrink_apply z' f x ▸ p _
  have a := h (.cell ((shrink M f).slice 0) 0 1) (by simp) fun x => by rw [Test.cell_apply _ _ one_ne_zero]; split_ifs; exacts [q _, le_rfl]
  have e : Test.cell ((shrink M f).slice 0) 0 1 0 = f 0 := by simp [Test.cell_apply, shrink_apply z']
  have b : 0 ≤ c.upto s (shrink M f - .cell ((shrink M f).slice 0) 0 1) := by
    rw [c.upto_of_zero (by simp [e, shrink_apply z'])]
    refine integral_nonneg fun x => sub_nonneg.2 ?_
    rw [Test.cell_apply _ _ one_ne_zero]
    split_ifs with m
    · simp only [Test.slice_apply, shrink_apply z']
      exact ((Test.hasLevel_iff.2 ⟨z, l⟩).periodic (by simp) (by simpa using smul_mem_lattice M m)).ge
    · exact q x
  rw [map_sub, c.upto_shrink z'] at b
  rw [e] at a
  linarith [upto_mono (c := c) p le]

def Split (c : Chain n) (y y' : ℝ) : Prop := ∃ s, Early c s 1 y ∧ Early c.mirror (-s) 1 y' ∧ ∀ M : ℕ, M ≠ 0 → c.fwd.scale M s ≤ s

theorem Split.mono {a b} : Split c y y' → a ≤ y → b ≤ y' → Split c a b
  | ⟨s, p, q, r⟩, l, m => ⟨s, fun f d z => (mul_le_mul_of_nonneg_left l (z 0)).trans (p f d z), fun f d z => (mul_le_mul_of_nonneg_left m (z 0)).trans (q f d z), r⟩

theorem splitProductTest_zero {k} : splitProductTest n k chi (narrow 1) 0 = 1 := by
  rw [splitProductTest_apply isEvenBump_chi (isEvenBump_narrow one_pos)]
  exact prod_eq_one fun i _ => by split_ifs <;> simp [lift, narrow_zero]

@[simp] theorem slabDiff_zero (i : Fin n) : slabDiff i 0 = 1 := by
  rw [slabDiff, diff, Test.sub_apply, translate_zero isEvenBump_chi (isEvenBump_narrow one_pos) le_rfl, splitProductTest_zero, sub_zero]

@[simp] theorem slabWave_zero (i : Fin n) : slabWave i 0 = 1 := by simp [slabWave, char, splitProductTest_zero]

@[simp] theorem integral_slabDiff (i : Fin n) : ∫ x, slabDiff i x = 0 := integral_sub_translate ..

@[simp] theorem integral_slabWave (i : Fin n) : ∫ x, slabWave i x = 0 := integral_realModulation level_product

structure IsTheta (M : ℕ) (θ : Test (Fin n) ℝ) : Prop where
  level : θ.level ∣ M
  nonneg (x : Fin n → 𝔸) : 0 ≤ θ x
  definite (x : Fin n → 𝔸) : 0 ≤ Test.mirror θ x

theorem IsTheta.act (h : IsTheta M φ) (p : 0 ≤ y) (g : GL (Fin n) ℝ) : IsTheta M (y • up g • φ) :=
  ⟨(Test.level_smul_dvd ..).trans (level_up h.1), fun _ => mul_nonneg p (h.2 _), fun x => by
    rw [map_smul, Test.smul_apply, mirror_act_apply]; exact mul_nonneg p (mul_nonneg (absDet_pos _).le (h.3 _))⟩

variable (n) in
theorem exists_thetas (z : M ≠ 0) (l) : ∃ (k : ℕ) (θ : ℕ → Test (Fin n) ℝ), (∀ j, IsTheta M (θ j)) ∧ Summable (fun j => (θ j).sobolev l) ∧
    ∀ J x, 1 + ‖real x‖ < 2 ^ J → Test.envelope M k x ≤ ∑ j ∈ range J, θ j x := by
  have z' : (M : ℚ) ≠ 0 := mod_cast z
  obtain ⟨θ, t, big⟩ : ∃ θ : Test (Fin n) ℝ, IsTheta M θ ∧ ∀ x, ‖real x‖ ≤ 2 → finite x ∈ lattice (Fin n) (M : ℚ)⁻¹ → 1 ≤ θ x := by
    obtain ⟨F, e⟩ := (GraphBandOrders.isPair_gauss (d := n)).schwartz
    have p (x) : 0 ≤ Test.cell F 0 1 x := by rw [Test.cell_apply _ _ one_ne_zero, e]; split_ifs; exacts [(GraphBandOrders.gauss_pos _).le, le_rfl]
    have t : IsTheta M (shrink M (Test.cell F 0 1)) := by
      refine ⟨Test.level_dvd fun _ => ⟨z, fun {x} a => ?_, fun {x y} a b => ?_⟩, fun x => shrink_apply z' _ x ▸ p _, fun x => ?_⟩
      · rw [shrink_apply z'] at a; simpa [smul_mem_lattice_iff z'] using (Test.hasLevel _).support a
      · simp only [shrink_apply z']
        exact (Test.hasLevel _).periodic (by simp [a]) (by rw [← map_sub, ← smul_sub, map_smul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (by simpa using lattice_le_one b) M)
      · rw [mirror_shrink z', GraphBandOrders.IsPair.mirror (G := F) (e ▸ GraphBandOrders.isPair_gauss), shrink_apply (inv_ne_zero z')]; exact p _
    refine ⟨_, t.act (Real.exp_pos (Real.pi * (M * 2) ^ 2)).le 1, fun x a b => ?_⟩
    rw [map_one, one_smul, Test.smul_apply, shrink_apply z', Test.cell_of_mem _ one_ne_zero (by simpa [smul_mem_lattice_iff z']), e, GraphBandOrders.gauss, smul_eq_mul,
      ← Real.exp_add, Real.one_le_exp_iff, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul]
    simp; gcongr
  let d : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.scalar _ (.mk0 2 two_ne_zero)
  obtain ⟨C, zC, le⟩ := Test.sobolev_act_le (up d) l
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt C one_lt_two
  have s0 (φ : Test (Fin n) ℝ) : 0 ≤ φ.sobolev l := le_max_of_le_left (φ.gauge_nonneg l)
  refine ⟨k, fun j => ((2 ^ k) ^ j : ℝ)⁻¹ • up (d ^ j) • θ, fun j => t.act (by positivity) _, .of_nonneg_of_le (fun _ => s0 _) (fun j => ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 lt)).mul_right (θ.sobolev l)), fun J x lt => ?_⟩
  · rw [Test.sobolev, map_smul, Test.gauge_smul, Test.gauge_smul, ← mul_max_of_nonneg _ _ (norm_nonneg _), div_pow, div_eq_inv_mul, mul_assoc, Real.norm_of_nonneg (by positivity)]
    gcongr
    induction j with
    | zero => simp [Test.sobolev]
    | succ j ih => rw [pow_succ', map_mul, mul_smul, pow_succ', mul_assoc]; exact (le _).trans (mul_le_mul_of_nonneg_left ih zC.le)
  have p (j) := (t.act (y := ((2 ^ k) ^ j)⁻¹) (by positivity) (d ^ j)).2 x
  by_cases m : finite x ∉ lattice (Fin n) (M : ℚ)⁻¹
  · rw [Test.envelope, Set.indicator_of_notMem m, zero_mul]; exact sum_nonneg fun j _ => p j
  rw [not_not] at m
  obtain ⟨j, a, b⟩ := exists_nat_pow_near (x := 1 + ‖real x‖) (by simp) one_lt_two
  refine le_trans ?_ (single_le_sum (fun j _ => p j) (mem_range.2 ((pow_lt_pow_iff_right₀ one_lt_two).1 (a.trans_lt lt))))
  have e : (up (d ^ j))⁻¹.1.mulVec x = vec ((2 ^ j : ℝ)⁻¹ • real x) (finite x) := by
    rw [← map_inv, up_mulVec, ← map_pow, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    ext i <;> simp [Matrix.mulVec_diagonal]
  rw [Test.envelope, Set.indicator_of_mem m, Pi.one_apply, mul_comm, Test.smul_apply, Test.act_apply, e, smul_eq_mul, pow_right_comm]
  gcongr
  exact big _ (by rw [real_vec, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), ← pow_succ]; linarith) m

theorem Early.le {k B} {θ : ℕ → Test (Fin n) ℝ} (h : Early c s M y) (z : M ≠ 0) (t : ∀ j, IsTheta M (θ j))
    (big : ∀ J x, 1 + ‖real x‖ < 2 ^ J → Test.envelope M k x ≤ ∑ j ∈ range J, θ j x) (le : ∀ J, ∑ j ∈ range J, (c.upto s (θ j) - θ j 0 * y) ≤ B)
    (l : φ.level ∣ M) (zero : φ 0 = 0) {A} (zA : 0 ≤ A) (env : ∀ x, φ x ≤ A * Test.envelope M k x) : c.upto s φ ≤ A * B := by
  have e (R) : Test.cutoff R φ 0 = 0 := by simp [Test.cutoff_apply, zero]
  have : Tendsto (fun R => c.upto s (Test.cutoff R φ)) atTop (𝓝 (c.upto s φ)) := by
    simp only [c.upto_of_zero (e _), c.upto_of_zero zero]
    exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => (Test.continuous _).aestronglyMeasurable)
      (.of_forall fun R => .of_forall (Test.norm_cutoff_le R φ)) (c.fwd.integrable_early zero s).norm (.of_forall fun x => tendsto_nhds_of_eventually_eq <|
        ((eventually_gt_atTop 0).and (eventually_ge_atTop _)).mono fun R a => φ.cutoff_eq a.1 a.2)
  refine le_of_tendsto this ((eventually_gt_atTop 0).mono fun R p => ?_)
  obtain ⟨J, lt⟩ := pow_unbounded_of_one_lt (1 + R) one_lt_two
  have := h (A • ∑ j ∈ range J, θ j - Test.cutoff R φ)
    (Test.level_sub_dvd ((Test.level_smul_dvd ..).trans (Test.level_sum_dvd fun j _ => (t j).1)) ((φ.level_cutoff_dvd R).trans l))
  simp only [Test.sub_apply, Test.smul_apply, Test.sum_apply, smul_eq_mul, e, map_sub, map_smul, map_sum, sub_nonneg] at this
  have b (x) : Test.cutoff R φ x ≤ A * ∑ j ∈ range J, θ j x := by
    obtain e | e := le_or_gt (Test.cutoff R φ x) 0
    · exact e.trans (mul_nonneg zA (sum_nonneg fun j _ => (t j).2 x))
    grw [← big J x (by linarith [Test.of_cutoff p e.ne']), ← env]
    exact mul_le_of_le_one_left (pos_of_mul_pos_right e Test.schwartzBump_nonneg).le (le_of_abs_le Test.abs_bump_le_one)
  grw [← le J, sum_sub_distrib, ← sum_mul]
  linarith [this b]

theorem sobolev_nonneg (φ : Test (Fin n) ℝ) (k) : 0 ≤ φ.sobolev k := le_max_of_le_left (φ.gauge_nonneg k)

variable {P : Type} [Divisors P]

end FormsAsCovers.Boundary.Lower
