import GaussianModel.QuaternionForms.Plane.Basic.ScalarsAndSpots
import GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal
variable {E E' : Type} [VField E] [VField E'] {γ α : Type*} [MulAction 𝔖 γ] {w : γ} {s s' t t' C C' : ℝ} {S : Set Site}

section
variable {a b : E} {A B : Set E} {κ κ' : ℝ}

theorem Tail.nonneg (h : Tail C κ a) : 0 ≤ C := by simpa using (rks_nonneg ..).trans (h 0 le_rfl)
theorem Tail.mono (h : Tail C κ a) (l : C ≤ C') (k : κ' ≤ κ) : Tail C' κ' a := fun s p => (h s p).trans (by have := h.nonneg.trans l; gcongr)

theorem Tail.of_le_v (h : -s ≤ v a) (p : 0 ≤ κ) : Tail (Real.exp (κ * s)) κ a := fun r _ => by
  obtain l | l := le_or_gt r s
  · rw [← Real.exp_add]; exact (rks_le_one ..).trans (Real.one_le_exp (by nlinarith))
  · rw [rks_eq_zero_of_le (r := -s) h (by linarith)]; positivity

theorem Tail.add (h : Tail C κ a) (k : Tail C' κ b) : Tail (C + C') κ (a + b) := fun s p => by grw [rks_add_le, h s p, k s p, add_mul]
theorem Tail.neg (h : Tail C κ a) : Tail C κ (-a) := by simpa [Tail] using h

theorem Tail.mul (h : Tail C κ a) (k : Tail C' κ b) : Tail (C + C') (κ / 2) (a * b) := fun s p => by
  grw [show -s = -(s / 2) + -(s / 2) by ring, rks_mul_le, h _ (by positivity), k _ (by positivity)]; ring_nf; rfl

theorem Tail.sum {F : Finset α} {a : α → E} (h : ∀ i ∈ F, Tail C κ (a i)) : Tail (F.card * C) κ (∑ i ∈ F, a i) := fun s p => by
  grw [rks_sum_le, Finset.sum_le_sum fun i m => h i m s p]; simp [mul_assoc]

theorem Tail.poleAt_le (h : Tail C κ a) (p : 0 < κ) (q : 0 ≤ s) : poleAt (-s) a ≤ .ofReal (C / κ * Real.exp (-κ * s)) := by
  refine (setLIntegral_mono' (g := fun r => .ofReal (C * Real.exp (κ * r))) measurableSet_Iio fun r l => ENNReal.ofReal_le_ofReal ?_).trans ?_
  · simpa using h (-r) (by grind)
  have := h.nonneg
  rw [setLIntegral_congr Iio_ae_eq_Iic, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Iic p _).const_mul C)
    (.of_forall fun _ => by positivity), integral_const_mul, integral_exp_mul_Iic p]
  ring_nf; rfl

theorem Moderate.mono (h : Moderate A) (l : B ⊆ A) : Moderate B := let ⟨C, κ, p, q, h⟩ := h; ⟨C, κ, p, q, fun a m => h a (l m)⟩

theorem Moderate.union (h : Moderate A) (k : Moderate B) : Moderate (A ∪ B) := by
  obtain ⟨C, κ, p, q, h⟩ := h; obtain ⟨C', κ', -, q', k⟩ := k
  exact ⟨max C C', min κ κ', by simp [p], lt_min q q', fun a m => m.elim (fun m => (h a m).mono (by simp) (by simp)) fun m => (k a m).mono (by simp) (by simp)⟩

theorem Moderate.of_le_v (h : ∀ a ∈ A, s ≤ v a) : Moderate A :=
  ⟨_, 1, Real.exp_pos _, one_pos, fun a m => .of_le_v (s := -s) (by simpa using h a m) zero_le_one⟩

theorem Moderate.add (h : Moderate A) (k : Moderate B) : Moderate (image2 (· + ·) A B) :=
  let ⟨_, _, p, q, h⟩ := h.union k; ⟨_, _, add_pos p p, q, forall_mem_image2.2 fun a m b n => (h a (.inl m)).add (h b (.inr n))⟩

theorem Moderate.sub (h : Moderate A) (k : Moderate B) : Moderate (image2 (· - ·) A B) :=
  let ⟨_, _, p, q, h⟩ := h.union k
  ⟨_, _, add_pos p p, q, forall_mem_image2.2 fun a m b n => sub_eq_add_neg a b ▸ (h a (.inl m)).add (h b (.inr n)).neg⟩

theorem Moderate.mul (h : Moderate A) (k : Moderate B) : Moderate (image2 (· * ·) A B) :=
  let ⟨_, _, p, q, h⟩ := h.union k; ⟨_, _, add_pos p p, half_pos q, forall_mem_image2.2 fun a m b n => (h a (.inl m)).mul (h b (.inr n))⟩

theorem Moderate.exists_poleAt_le (h : Moderate A) {ε : ℝ≥0∞} (p : 0 < ε) : ∃ s, ∀ a ∈ A, poleAt s a ≤ ε := by
  obtain ⟨C, κ, -, q, h⟩ := h
  have := ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos q))).const_mul (C / κ))
  obtain ⟨s, l, z⟩ := ((this.eventually_le_const (u := ε) (by simpa)).and (eventually_ge_atTop 0)).exists
  exact ⟨-s, fun a m => ((h a m).poleAt_le q z).trans l⟩

theorem Moderate.poleAt_le_of_rks (h : Moderate A) (s : ℝ) {ε : ℝ≥0∞} (p : 0 < ε) : ∃ δ > 0, ∀ a ∈ A, rks s a ≤ δ → poleAt s a ≤ ε := by
  obtain ⟨η, -, z, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos p.ne')
  obtain ⟨r, h⟩ := h.exists_poleAt_le z
  have z := ENNReal.ofReal_pos.1 z
  refine ⟨η / (|s - r| + 1), by positivity, fun a m k => ?_⟩
  rw [le_div_iff₀ (by positivity)] at k
  grw [poleAt_le_add r, h a m, ← ENNReal.add_halves ε, ← l]
  gcongr; nlinarith [le_abs_self (s - r), rks_nonneg s a]

end

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U U' K : Set X} {a b : X → E} {y : X}

theorem LocBounded.const {c : E} (h : s ≤ v c) : LocBounded U fun _ => c := fun _ _ _ => ⟨s, fun _ _ => h⟩
theorem LocBounded.mono (h : LocBounded U a) (l : U' ⊆ U) : LocBounded U' a := fun K s => h K (s.trans l)

theorem LocBounded.add (h : LocBounded U a) (k : LocBounded U b) : LocBounded U fun y => a y + b y := fun K s c =>
  let ⟨C, h⟩ := h K s c; let ⟨D, k⟩ := k K s c; ⟨min C D, fun y m => le_v_add (le_v_of_le (h y m) (by simp)) (le_v_of_le (k y m) (by simp))⟩

theorem LocBounded.sub (h : LocBounded U a) (k : LocBounded U b) : LocBounded U fun y => a y - b y := by
  simpa [sub_eq_add_neg] using h.add (b := fun y => -b y) (by simpa [LocBounded] using k)

theorem LocBounded.mul (h : LocBounded U a) (k : LocBounded U b) : LocBounded U fun y => a y * b y := fun K s c =>
  let ⟨_, h⟩ := h K s c; let ⟨_, k⟩ := k K s c; ⟨_, fun y m => le_v_mul (h y m) (k y m)⟩

theorem LocBounded.sum {F : Finset α} {a : α → X → E} (h : ∀ i ∈ F, LocBounded U (a i)) : LocBounded U fun y => ∑ i ∈ F, a i y :=
  Finset.sum_fn F a ▸ Finset.sum_induction a (LocBounded U) (fun _ _ => .add) (.const (c := 0) (s := 0) (by simp)) h

theorem LocBounded.copy (h : LocBounded U a) (g : 𝔖) : LocBounded U fun y => g • a y := by simpa [LocBounded] using h

theorem LocBounded.comp (h : LocBounded U a) {V : Set Y} {f : Y → X} (c : ContinuousOn f V) (m : MapsTo f V U) : LocBounded V fun y => a (f y) :=
  fun K s k => by simpa using h (f '' K) (m.mono_left s).image_subset (k.image_of_continuousOn (c.mono s))

theorem IsFun.continuousOn (h : IsFun U a) : ContinuousOn (fun y => toMeas (a y)) U := fun y m => tendstoM_iff.1 (h.cont y m)
theorem IsFun.const {c : E} (h : Moderate {c}) : IsFun U fun _ => c := ⟨fun _ _ => tendstoM_const, fun _ _ _ => h.mono (by grind)⟩
theorem IsFun.const_of_le_v {c : E} (h : s ≤ v c) : IsFun U fun _ => c := .const (.of_le_v (s := s) (by simpa))
theorem IsFun.comp (h : IsFun U a) {V : Set Y} {f : Y → X} (c : ContinuousOn f V) (m : MapsTo f V U) : IsFun V fun y => a (f y) :=
  ⟨fun y n => (h.cont _ (m n)).comp ((c y n).tendsto_nhdsWithin m),
    fun K s k => by simpa [image_image] using h.moderate (f '' K) (m.mono_left s).image_subset (k.image_of_continuousOn (c.mono s))⟩

theorem IsFun.mono (h : IsFun U a) (l : U' ⊆ U) : IsFun U' a := h.comp continuousOn_id l

theorem IsFun.congr (h : IsFun U a) (e : EqOn a b U) : IsFun U b :=
  ⟨fun y m => e m ▸ (h.cont y m).congr (eventually_nhdsWithin_of_forall e), fun K s c => (e.mono s).image_eq ▸ h.moderate K s c⟩

theorem IsFun.add (h : IsFun U a) (k : IsFun U b) : IsFun U fun y => a y + b y :=
  ⟨fun y m => (h.cont y m).add (k.cont y m), fun K s c => ((h.moderate K s c).add (k.moderate K s c)).mono
    (image_subset_iff.2 fun y m => mem_image2_of_mem ⟨y, m, rfl⟩ ⟨y, m, rfl⟩)⟩

theorem IsFun.mul (h : IsFun U a) (k : IsFun U b) : IsFun U fun y => a y * b y :=
  ⟨fun y m => (h.cont y m).mul (k.cont y m), fun K s c => ((h.moderate K s c).mul (k.moderate K s c)).mono
    (image_subset_iff.2 fun y m => mem_image2_of_mem ⟨y, m, rfl⟩ ⟨y, m, rfl⟩)⟩

theorem IsFun.neg (h : IsFun U a) : IsFun U fun y => -a y := by simpa using (IsFun.const_of_le_v (c := -1) (s := 0) (by simp)).mul h
theorem IsFun.sub (h : IsFun U a) (k : IsFun U b) : IsFun U fun y => a y - b y := by simpa [sub_eq_add_neg] using h.add k.neg

theorem IsFun.sum {F : Finset α} {a : α → X → E} (h : ∀ i ∈ F, IsFun U (a i)) : IsFun U fun y => ∑ i ∈ F, a i y :=
  Finset.sum_fn F a ▸ Finset.sum_induction a (IsFun U) (fun _ _ => .add) (.const_of_le_v (c := 0) (s := 0) (by simp)) h

theorem IsFun.copy (h : IsFun U a) (g : 𝔖) : IsFun U fun y => g • a y :=
  ⟨fun y m => (h.cont y m).smul g, by simpa [Moderate, Tail] using h.moderate⟩

theorem IsFun.map (h : IsFun U a) (φ : E →ᵥ E') : IsFun U fun y => φ (a y) :=
  ⟨fun y m => (h.cont y m).map φ, by simpa [Moderate, Tail] using h.moderate⟩

theorem exists_uniform_rks {X : Type*} [MetricSpace X] {K : Set X} {a : X → E} (h : ContinuousOn (fun y => toMeas (a y)) K) (c : IsCompact K)
    (s : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ y ∈ K, ∀ y' ∈ K, dist y y' < δ → rks s (a y - a y') ≤ ε := by
  obtain ⟨δ, q, l⟩ := Metric.uniformContinuousOn_iff.1 (c.uniformContinuousOn_of_continuous h) (ε / 2 ^ ⌈s⌉₊) (by positivity)
  refine ⟨δ, q, fun y m y' m' d => ?_⟩
  grw [rks_mono _ (Nat.le_ceil s), rks_le_distInMeasureFromZero, ← dist_toMeas, l y m y' m' d]; field_simp; rfl

theorem IsFun.uniform {X : Type*} [MetricSpace X] {K : Set X} {a : X → E} (h : IsFun K a) (c : IsCompact K) (s : ℝ) {ε : ℝ≥0∞} (p : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ K, ∀ y' ∈ K, dist y y' < δ → poleAt s (a y - a y') ≤ ε := by
  have k := h.moderate K .rfl c
  obtain ⟨η, q, l⟩ := (k.sub k).poleAt_le_of_rks s p
  obtain ⟨δ, q, u⟩ := exists_uniform_rks h.continuousOn c s q
  exact ⟨δ, q, fun y m y' m' d => l _ (mem_image2_of_mem ⟨y, m, rfl⟩ ⟨y', m', rfl⟩) (u y m y' m' d)⟩

variable [SecondCountableTopology X]

end QuaternionForms
