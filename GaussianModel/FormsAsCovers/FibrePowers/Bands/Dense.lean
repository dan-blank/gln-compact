import GaussianModel.FormsAsCovers.FibrePowers.Bands.Averaging
import GaussianModel.FormsAsCovers.FibrePowers.Bands.Theta
import GaussianModel.Foundations.Zeros.Primes
import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.Zeros.Margin.FourierVanishing
import GaussianModel.Foundations.Zeros.Margin.PositiveTrace
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Rules Filter Topology MeasureTheory Real
open GaussianFoundations.Zeros (flowTestFunctions URep Spectrum)
open Complex (I)
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} [C.Wide] {S : Spectrum Z} {A θ θ' : Z → ℝ} {M ε : ℝ} {h : ℕ → ℝ}

theorem exists_size_le (Z : GaussianFoundations.Flow) : ∃ K : ℝ, ∀ {M} {A : Z → ℝ}, Continuous A → Bound 1 M A → Bound (-1) M A → Integrable A (both Z) ∧ size A ≤ M * K := by
  have i : Integrable (fun z => exp (-|Z.pos z| - Z.pos z / 2)) (both Z) := by
    refine integrable_both.2 (((Z.measurePreserving_pos.integrable_comp_of_integrable (Zeros.Margins.integrable_decay one_half_pos)).const_mul 2).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => ?_))
    rw [Flow.exp, norm_of_nonneg (by positivity), mul_one_add, ← exp_add, two_mul, Function.comp_apply]
    gcongr <;> linarith [le_abs_self (Z.pos z), neg_abs_le (Z.pos z)]
  refine ⟨∫ z, exp (-|Z.pos z| - Z.pos z / 2) ∂both Z, fun {M A} c a b => ?_⟩
  have l (z) : |A z| ≤ M * exp (-|Z.pos z| - Z.pos z / 2) := by
    obtain e | e := abs_choice (Z.pos z) <;> rw [e]
    exacts [(b z).trans_eq (by ring_nf), (a z).trans_eq (by ring_nf)]
  have j := (i.const_mul M).mono' c.aestronglyMeasurable (.of_forall l)
  exact ⟨j, (integral_mono j.abs (i.const_mul M) l).trans_eq (integral_const_mul ..)⟩

theorem mult_nonneg (S : Spectrum Z) (χ t) : 0 ≤ S.m χ t := (eq_or_ne (S.m χ t) 0).elim (·.ge) fun n => zero_le_one.trans (S.one_le n)

theorem exists_decay (c : Continuous A) (k : HasCompactSupport A) (r) : ∃ M, Bound r M A :=
  ⟨_, (exists_bound c k).choose_spec.inside (exists_inside k).choose_spec r⟩

theorem decay_limit (s : Summable (h · ^ 2)) (one : ∑' n, h n ^ 2 ≤ 1) (a : A ∈ flowTestFunctions Z) (t : ∀ z, Tendsto (spreads h · A z) atTop (𝓝 (θ z))) (c) : ∃ M, Bound c M θ := by
  obtain ⟨f, -, lim, bound⟩ := exists_limit s one a
  obtain rfl : f = θ := funext fun z => tendsto_nhds_unique (lim z) (t z)
  obtain ⟨_, m⟩ := exists_curveThetaIntegral a c
  obtain ⟨_, k⟩ := exists_decay (Zeros.flowTestFunctions.continuous a) (Zeros.flowTestFunctions.compact a) c
  rw [← sub_add_cancel f A]
  exact ⟨_, (bound m 0).add k⟩

theorem exists_theta_limit (G : S.Gives C.energy) (s : Summable (h · ^ 2)) (one : ∑' n, h n ^ 2 ≤ 1) (a : A ∈ flowTestFunctions Z) (p : 0 ≤ A)
    (kill : ∀ (σ : URep Z) (t : ℝ), σ.Irreducible → S.m σ.char t ≠ 0 → σ.hat (1 / 2 + t * I) A = 0 ∨ ∃ n, cos (t * h n) = 0) :
    ∃ θ, IsTheta C θ ∧ ∀ z, Tendsto (spreads h · A z) atTop (𝓝 (θ z)) := by
  obtain ⟨θ, c, lim, b⟩ := exists_limit s one a
  obtain ⟨M, m⟩ := exists_curveThetaIntegral a 1
  obtain ⟨M', m'⟩ := exists_curveThetaIntegral a (-1)
  obtain ⟨K, k⟩ := exists_size_le Z
  have fin (n) : C.Fin (spreads h n A) := (G.of_test (spreads_mem a h n) (spreads_nonneg p h n)).1
  have near (n) := k (M := exp (1 / 2) * max M M' * ∑' k, h (k + n) ^ 2) (c.sub (Zeros.flowTestFunctions.continuous (spreads_mem a h n)))
    ((b m n).mono (by rw [one_pow]; gcongr; simp)) ((b m' n).mono (by rw [neg_one_sq]; gcongr; simp))
  have energy : Tendsto (fun n => 2 * C.E (spreads h n A)) atTop (𝓝 0) := by
    have e (χ t) : ∃ f : ℕ → ℝ, (∀ n, S.m χ t * Zeros.normSq χ t (spreads h n A) = f n ∧ ‖f n‖ ≤ S.m χ t * Zeros.normSq χ t A) ∧ ∀ᶠ n in atTop, f n = 0 := by
      obtain z | z := eq_or_ne (S.m χ t) 0
      · exact ⟨0, by simp [z], .of_forall fun _ => rfl⟩
      obtain ⟨σ, i, rfl⟩ := S.irr z
      have := mult_nonneg S σ.char t
      refine ⟨_, fun n => ⟨rfl, ?_⟩, ?_⟩ <;> simp only [σ.normSq_eq t (Zeros.flowTestFunctions.isBdd (spreads_mem a _ _)), σ.normSq_eq t (Zeros.flowTestFunctions.isBdd a), hat_spreads a]
      · open scoped Matrix.Norms.Frobenius in
        rw [norm_of_nonneg (mul_nonneg this (sq_nonneg _)), norm_smul, mul_pow]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) this
        rw [norm_eq_abs, sq_abs, ← Finset.prod_pow]; exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => cos_sq_le_one _
      obtain z | ⟨n, z⟩ := kill σ t i z
      · rw [z]; open scoped Matrix.Norms.Frobenius in simp
      · filter_upwards [eventually_gt_atTop n] with j l
        rw [Finset.prod_eq_zero (Finset.mem_range.2 l) z]; open scoped Matrix.Norms.Frobenius in simp
    choose f e zero using e
    have t := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n (x : (Z → ℂ) × ℝ) => f x.1 x.2 n) (g := fun _ => 0) (G.hasSum (fin 0)).summable
      (fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (zero x.1 x.2))) (.of_forall fun n x => (e x.1 x.2 n).2)
    rw [tsum_zero] at t
    exact t.congr fun n => (tsum_congr fun x : (Z → ℂ) × ℝ => (e x.1 x.2 n).1.symm).trans (G.hasSum (fin n)).tsum_eq
  refine ⟨θ, ⟨fun z => ge_of_tendsto' (lim z) fun n => spreads_nonneg p h n z, c, by simpa using (near 0).1.add (integrable_open (fin 0).isOpen), fun ε e => ?_⟩, lim⟩
  obtain ⟨n, u, v⟩ := ((energy.eventually_le_const e).and ((((tendsto_sum_nat_add (h · ^ 2)).const_mul (exp (1 / 2) * max M M')).mul_const K).eventually_le_const
    (u := ε) (by simpa))).exists
  exact ⟨_, fin n, by linarith, (near n).2.trans v⟩

theorem exists_steps (S : Spectrum Z) (F : Finset (Z → ℂ)) (p : 0 < ε) : ∃ (s : Finset ℝ) (h : ℕ → ℝ), Summable (h · ^ 2) ∧ ∑' n, h n ^ 2 ≤ ε ∧
    ∀ χ ∈ F, ∀ t ∉ s, S.m χ t ≠ 0 → ∃ n, cos (t * h n) = 0 := by
  classical
  obtain ⟨f, sum, pos, le⟩ : ∃ f : ℝ → ℝ, Summable f ∧ 0 ≤ f ∧ ∀ χ ∈ F, ∀ t, S.m χ t ≠ 0 → 1 / (1 + t ^ 2) ≤ f t :=
    have z (t : ℝ) (χ) (_ : χ ∈ F) : 0 ≤ S.m χ t / (1 + t ^ 2) := div_nonneg (mult_nonneg ..) (by positivity)
    ⟨_, summable_sum fun χ _ => S.summable χ, fun t => Finset.sum_nonneg (z t), fun χ m t n => le_trans (by gcongr; exact S.one_le n) (Finset.single_le_sum (z t) m)⟩
  obtain ⟨u, inj, sub⟩ : ∃ u : ℕ → ℝ, u.Injective ∧ f.support ⊆ .range u := by
    have := (sum.countable_support.union (Set.countable_range ((↑) : ℕ → ℝ))).to_subtype
    have := ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono (Set.subset_union_right (s := f.support))).to_subtype
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(f.support ∪ Set.range ((↑) : ℕ → ℝ))) := inferInstance
    exact ⟨_, Subtype.val_injective.comp e.injective, fun t m => ⟨e.symm ⟨t, .inl m⟩, by simp⟩⟩
  let g (n) := if (π / 2 / u n) ^ 2 ≤ π ^ 2 * f (u n) then π / 2 / u n else 0
  have s : Summable (g · ^ 2) := ((sum.comp_injective inj).mul_left (π ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by
    unfold g; split_ifs with l
    exacts [l, by simpa using mul_nonneg (sq_nonneg π) (pos (u n))]
  obtain ⟨N, small, far⟩ := (((tendsto_sum_nat_add (g · ^ 2)).eventually_le_const p).and
    (eventually_forall_ge_atTop.2 ((sum.comp_injective inj).tendsto_atTop_zero.eventually_le_const one_half_pos))).exists
  refine ⟨(Finset.range N).image u, fun n => g (n + N), (summable_nat_add_iff N).2 s, small, fun χ m t out ne => ?_⟩
  have l := le χ m t ne
  obtain ⟨n, rfl⟩ := sub (l.trans_lt' (by positivity)).ne'
  have big : N ≤ n := not_lt.1 fun l => out (Finset.mem_image_of_mem _ (by simpa))
  rw [div_le_iff₀ (by positivity)] at l
  have one : 1 ≤ u n ^ 2 := by linarith [mul_le_mul_of_nonneg_right (show f (u n) ≤ _ from far n big) (by positivity : 0 ≤ 1 + u n ^ 2)]
  have ne : u n ≠ 0 := fun e => by norm_num [e] at one
  have : (π / 2 / u n) ^ 2 ≤ π ^ 2 * f (u n) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show 1 / 4 ≤ f (u n) * u n ^ 2 by linarith [le_mul_of_one_le_right (show 0 ≤ f (u n) from pos _) one]) (sq_nonneg π)]
  exact ⟨n - N, by simp [big, g, this, mul_div_cancel₀ _ ne]⟩

theorem slide_eq_shift (x : ℝ) (A : Z → ℝ) : slide x A = exp (-x / 2) • Z.shift (Z.real x) A := slide_eq

theorem IsTheta.slide (k : IsTheta C θ) (x) : IsTheta C (slide x θ) := by
  have s {A : Z → ℝ} (i : Integrable A (both Z)) : Integrable (Z.shift (Z.real x) A) (both Z) ∧ size (Z.shift (Z.real x) A) ≤ (1 + exp x) * size A := by
    have j {A : Z → ℝ} (i : Integrable A (both Z)) : Integrable (Z.shift (Z.real x) A) (both Z) :=
      integrable_both.2 ((((integrable_of_both i).1.add ((integrable_of_both i).2.1.const_mul (exp x))).comp_mul_right (Z.real x)⁻¹).congr
        (.of_forall fun z => by simp [Flow.shift]; field_simp))
    have e {A : Z → ℝ} (i : Integrable A (both Z)) : size A = mass |A| + comass |A| := by
      simpa only [size, integral_both, one_add_mul] using! integral_add (integrable_of_both i.abs).1 (integrable_of_both i.abs).2.1
    refine ⟨j i, ?_⟩
    rw [e i, e (j i), show |Z.shift (Z.real x) A| = Z.shift (Z.real x) |A| from rfl, mass_shift, comass_shift, Z.exp_real]
    linarith [mul_nonneg (exp_pos x).le (show 0 ≤ mass |A| from integral_nonneg (abs_nonneg _)),
      show 0 ≤ comass |A| from integral_nonneg fun z => mul_nonneg (Z.exp_pos z).le (abs_nonneg (A z))]
  rw [slide_eq_shift]
  refine .smul ⟨fun z => k.nonneg (z * (Z.real x)⁻¹), k.continuous.comp (by fun_prop), (s k.integrable).1, fun ε e => ?_⟩ (exp_pos _).le
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (1 + exp x)
  obtain ⟨ψ, f, a, b⟩ := k.near δ d
  exact ⟨_, (f.shift (Z.real x)).1, by grw [(f.shift _).2, Z.exp_real, a]; linarith, (s (k.integrable.sub (integrable_open f.isOpen))).2.trans (by grw [b, l])⟩

variable [Zeros.Riemann] (G : S.Gives C.energy)
include G

end FormsAsCovers.Powers.Bands
