import Mathlib
import Functoriality.SmallRank.Statements.MaassForms.SatoTate
import Functoriality.SmallRank.Statements.ArtinConjecture.FiniteExtensionForm
import Functoriality.SmallRank.LFunctions.SatoTate.TauberianKernels
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap
noncomputable section
namespace ArtinSatoTate
namespace LaplaceFourierPhase

def ph (t v : ℝ) : ℂ := cexp (((-2 * Real.pi * t * v : ℝ) : ℂ) * I)

lemma norm_phase_eq_one (t v : ℝ) : ‖ph t v‖ = 1 := norm_exp_ofReal_mul_I _

lemma four (ψ : ℝ → ℂ) (v : ℝ) : 𝓕 ψ v = ∫ t : ℝ, ph t v * ψ t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [ph, smul_eq_mul]

lemma phase (ε t u y : ℝ) : cexp (-(ε : ℂ) * u) * ph t (u - y) =
    cexp (-((ε : ℂ) + 2 * Real.pi * t * I) * u) * ph t (-y) := by
  unfold ph
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma fubini_integral_laplace_mul_fourier_eq (φ : ℝ → ℂ) (G : ℂ → ℂ) (C : ℝ) (hφ : Measurable φ) (hC : ∀ u, ‖φ u‖ ≤ C)
    (hG : ∀ z : ℂ, 0 < z.re → G z = ∫ u in Ioi (0 : ℝ), φ u * cexp (-z * u))
    (ψ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ∫ u in Ioi (0 : ℝ), φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y) =
      ∫ t : ℝ, ψ t * G ((ε : ℂ) + 2 * Real.pi * t * I) * ph t (-y) := by
  have hψm : Measurable (ψ : ℝ → ℂ) := ψ.continuous.measurable
  have hint : Integrable (Function.uncurry fun (u t : ℝ) =>
      φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Integrable (fun u : ℝ => C * Real.exp (-ε * u)) (volume.restrict (Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 hε).const_mul C
    have h2 : Integrable (fun t : ℝ => ‖ψ t‖) volume := ψ.integrable.norm
    refine (h1.mul_prod h2).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry ph
      have a1 : Measurable fun p : ℝ × ℝ => φ p.1 := hφ.comp measurable_fst
      have a2 : Measurable fun p : ℝ × ℝ => ψ p.2 := hψm.comp measurable_snd
      fun_prop
    · refine ae_of_all _ fun p => ?_
      obtain ⟨u, t⟩ := p
      simp only [Function.uncurry, norm_mul, norm_phase_eq_one, one_mul, Complex.norm_exp]
      have e : (-(ε : ℂ) * u).re = -ε * u := by simp
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le) (norm_nonneg _)
  have hL : ∀ u : ℝ, φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y) =
      ∫ t : ℝ, φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t) := fun u => by
    rw [four, integral_const_mul]
  have hR : ∀ t : ℝ, ∫ u in Ioi (0 : ℝ), φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t) =
      ψ t * G ((ε : ℂ) + 2 * Real.pi * t * I) * ph t (-y) := fun t => by
    have h : ∀ u : ℝ, φ u * cexp (-(ε : ℂ) * u) * (ph t (u - y) * ψ t) =
        φ u * cexp (-((ε : ℂ) + 2 * Real.pi * t * I) * u) * (ψ t * ph t (-y)) := fun u => by
      have := phase ε t u y
      linear_combination (φ u * ψ t) * this
    simp_rw [h]
    rw [integral_mul_const, ← hG _ (by simpa using hε)]
    ring
  simp_rw [hL]
  rw [integral_integral_swap hint]
  simp_rw [hR]

lemma limL (φ : ℝ → ℂ) (C : ℝ) (hφ : Measurable φ) (hC : ∀ u, ‖φ u‖ ≤ C) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    Tendsto (fun ε : ℝ => ∫ u in Ioi (0 : ℝ), φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), φ u * 𝓕 (ψ : ℝ → ℂ) (u - y))) := by
  have hF : Continuous (𝓕 (ψ : ℝ → ℂ)) := (𝓕 ψ : 𝓢(ℝ, ℂ)).continuous
  have hFi : Integrable (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u - y)) :=
    Integrable.comp_sub_right (𝓕 ψ : 𝓢(ℝ, ℂ)).integrable y
  have hFm : Measurable (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u - y)) :=
    hF.measurable.comp (measurable_id.sub_const y)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => C * ‖𝓕 (ψ : ℝ → ℂ) (u - y)‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hε' : (0 : ℝ) < ε := hε
    have hu' : (0 : ℝ) < u := hu
    have e : ‖cexp (-(ε : ℂ) * u)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have : (-(ε : ℂ) * u).re = -(ε * u) := by simp
      rw [this]
      exact Real.exp_le_one_iff.2 (by nlinarith [mul_pos hε' hu'])
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖φ u‖ * ‖cexp (-(ε : ℂ) * u)‖ ≤ ‖φ u‖ * 1 :=
          mul_le_mul_of_nonneg_left e (norm_nonneg _)
      _ ≤ C := by simpa using hC u
  · exact (hFi.norm.const_mul C).integrableOn
  · refine ae_of_all _ fun u => ?_
    have : Tendsto (fun ε : ℝ => φ u * cexp (-(ε : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y)) (𝓝 0)
        (𝓝 (φ u * cexp (-((0 : ℝ) : ℂ) * u) * 𝓕 (ψ : ℝ → ℂ) (u - y))) :=
      (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds

lemma tendsto_integral_schwartz_vertical_line (G : ℂ → ℂ) (hG : ContinuousOn G {z | 0 ≤ z.re}) (ψ : 𝓢(ℝ, ℂ))
    (hψ : HasCompactSupport (ψ : ℝ → ℂ)) (y : ℝ) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, ψ t * G ((ε : ℂ) + 2 * Real.pi * t * I) * ph t (-y))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, ψ t * G (2 * Real.pi * t * I) * ph t (-y))) := by
  have hre : ∀ ε t : ℝ, ((ε : ℂ) + 2 * Real.pi * t * I).re = ε := fun ε t => by simp
  set S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + 2 * Real.pi * p.2 * I) '' (Icc 0 1 ×ˢ tsupport ψ)
    with hSdef
  have hSc : IsCompact S := (isCompact_Icc.prod hψ).image (by fun_prop)
  have hSs : S ⊆ {z | 0 ≤ z.re} := by
    rintro _ ⟨⟨ε, t⟩, ⟨h1, -⟩, rfl⟩
    simpa using h1.1
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn (hG.mono hSs)
  have hph : Continuous fun t : ℝ => ph t (-y) := by unfold ph; fun_prop
  have hc : ∀ ε : ℝ, 0 ≤ ε → Continuous fun t : ℝ => G ((ε : ℂ) + 2 * Real.pi * t * I) :=
    fun ε hε => hG.comp_continuous (by fun_prop) fun t => by simpa using hε
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖ψ t‖ * M) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((ψ.continuous.mul (hc ε (le_of_lt hε))).mul hph).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine ae_of_all _ fun t => ?_
    rw [norm_mul, norm_phase_eq_one, mul_one, norm_mul]
    by_cases ht : t ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_left
        (hM _ ⟨(ε, t), ⟨⟨hε.1.le, hε.2.le⟩, ht⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport ht]
      simp
  · exact ψ.integrable.norm.mul_const M
  · refine ae_of_all _ fun t => ?_
    have hz : ((0 : ℝ) : ℂ) + 2 * Real.pi * t * I ∈ {z : ℂ | 0 ≤ z.re} := by simp
    have h1 : Tendsto (fun ε : ℝ => (ε : ℂ) + 2 * Real.pi * t * I) (𝓝[>] 0)
        (𝓝[{z : ℂ | 0 ≤ z.re}] (((0 : ℝ) : ℂ) + 2 * Real.pi * t * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simpa using le_of_lt hε
    have h2 := ((hG _ hz).tendsto.comp h1).const_mul (ψ t) |>.mul_const (ph t (-y))
    simpa using h2

lemma rl (h : ℝ → ℂ) : Tendsto (fun y : ℝ => ∫ t : ℝ, h t * ph t (-y)) atTop (𝓝 0) := by
  have := (Real.zero_at_infty_fourier h).comp
    (tendsto_neg_atTop_atBot.mono_right (atBot_le_cocompact (α := ℝ)))
  refine this.congr fun y => ?_
  simp only [Function.comp, four, mul_comm]

end LaplaceFourierPhase
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap Classical
noncomputable section
namespace ArtinSatoTate
def Lap : Prop := ∀ (φ : ℝ → ℂ) (G : ℂ → ℂ) (C : ℝ), Measurable φ → (∀ u, ‖φ u‖ ≤ C) →
  ContinuousOn G {z | 0 ≤ z.re} → (∀ z : ℂ, 0 < z.re → G z = ∫ u in Ioi (0 : ℝ), φ u * cexp (-z * u)) →
  ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ →
    Tendsto (fun y : ℝ => ∫ u in Ioi (0 : ℝ), φ u * 𝓕 (ψ : ℝ → ℂ) (u - y)) atTop (𝓝 0)
def TauberianTheorem : Prop := ∀ (S : ℝ → ℝ) (A C : ℝ), Monotone S → (∀ x, 0 ≤ S x) → (∀ x, 1 ≤ x → S x ≤ C * x) →
  (∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ → Tendsto (fun y : ℝ => ∫ u in Ioi (0 : ℝ),
    ((S (Real.exp u) * Real.exp (-u) - A : ℝ) : ℂ) * 𝓕 (ψ : ℝ → ℂ) (u - y)) atTop (𝓝 0)) →
  Tendsto (fun x => S x / x) atTop (𝓝 A)
def WienerIkeharaChebyshev : Prop := ∀ (b : ℕ → ℝ) (A C : ℝ) (G : ℂ → ℂ), (∀ n, 0 ≤ b n) → (∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) →
  ContinuousOn G {s | 1 ≤ s.re} → (∀ s : ℂ, 1 < s.re → G s = LSeries (fun n => (b n : ℂ)) s - A / (s - 1)) →
  Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, b n) / X) atTop (𝓝 A)
def Orth : Prop := ∀ k : ℕ, ∫ x in (-2 : ℝ)..2, (Polynomial.Chebyshev.S ℝ k).eval x * (1 / (2 * Real.pi) * √(4 - x ^ 2)) =
  if k = 0 then 1 else 0
def hs (α : ℂ) (k : ℕ) : Multiset ℂ := (Finset.range (k + 1)).val.map fun j => α ^ (k - j) * α⁻¹ ^ j
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Complex
noncomputable section
namespace ArtinSatoTate
namespace WienerIkeharaTauberian

def S (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n

def phi (b : ℕ → ℝ) (A : ℝ) (u : ℝ) : ℂ := ((S b (Real.exp u) * Real.exp (-u) - A : ℝ) : ℂ)

variable {b : ℕ → ℝ} {A C : ℝ}

theorem S_mono (hb : ∀ n, 0 ≤ b n) : Monotone (S b) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_le_floor h))
    (fun i _ _ => hb i)

theorem S_nonneg (hb : ∀ n, 0 ≤ b n) (x : ℝ) : 0 ≤ S b x := Finset.sum_nonneg fun i _ => hb i

theorem C_nonneg (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) : 0 ≤ C := by
  have := hC 1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one] at this
  exact (hb 1).trans this

theorem S_le (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) {x : ℝ}
    (hx : 0 ≤ x) : S b x ≤ C * x :=
  (hC ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (C_nonneg hb hC))

theorem S_exp_bound (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) (u : ℝ) :
    |S b (Real.exp u) * Real.exp (-u)| ≤ C := by
  have h0 : 0 ≤ S b (Real.exp u) * Real.exp (-u) :=
    mul_nonneg (S_nonneg hb _) (Real.exp_pos _).le
  rw [abs_of_nonneg h0]
  have h1 := S_le hb hC (Real.exp_pos u).le
  calc S b (Real.exp u) * Real.exp (-u) ≤ C * Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C := by rw [mul_assoc, ← Real.exp_add]; simp

theorem phi_bound (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) (u : ℝ) :
    ‖phi b A u‖ ≤ C + |A| := by
  rw [phi, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add_left (S_exp_bound hb hC u) _)

theorem meas_main (hb : ∀ n, 0 ≤ b n) :
    Measurable fun u : ℝ => S b (Real.exp u) * Real.exp (-u) :=
  ((S_mono hb).measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_neg)

theorem phi_meas (hb : ∀ n, 0 ≤ b n) : Measurable (phi b A) :=
  Complex.measurable_ofReal.comp ((meas_main hb).sub_const A)

theorem exp_image : Real.exp '' Ioi (0 : ℝ) = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.one_lt_exp_iff.2 hu
  · intro ht
    have ht' : (1 : ℝ) < t := ht
    exact ⟨Real.log t, Real.log_pos ht', Real.exp_log (by linarith)⟩

theorem cpow_exp (u : ℝ) (w : ℂ) : ((Real.exp u : ℝ) : ℂ) ^ w = cexp (u * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]

theorem subst (z : ℂ) :
    ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (b k : ℂ)) * (t : ℂ) ^ (-((1 + z) + 1)) =
      ∫ u in Ioi (0 : ℝ), ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := Real.exp)
    (f' := Real.exp) measurableSet_Ioi (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (b k : ℂ)) * (t : ℂ) ^ (-((1 + z) + 1)))
  rw [exp_image] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hs : (∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, (b k : ℂ)) = ((S b (Real.exp u) : ℝ) : ℂ) := by
    simp [S]
  have he : cexp (u : ℂ) * cexp (u * (-((1 + z) + 1))) = cexp (-(u : ℂ)) * cexp (-z * u) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp only [hs, cpow_exp, abs_of_pos (Real.exp_pos u), Complex.real_smul]
  push_cast
  linear_combination ((S b (Real.exp u) : ℝ) : ℂ) * he

theorem lseries_eq (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) {z : ℂ}
    (hz : 0 < z.re) : LSeries (fun n => (b n : ℂ)) (1 + z) = (1 + z) *
      ∫ u in Ioi (0 : ℝ), ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, b k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hb i), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact hC n
  rw [LSeries_eq_mul_integral_of_nonneg b zero_le_one (by simpa using hz) hO hb, subst]

theorem lap_eq (hb : ∀ n, 0 ≤ b n) (hC : ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, b n ≤ C * X) {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, 1 < s.re → G s = LSeries (fun n => (b n : ℂ)) s - A / (s - 1)) {z : ℂ}
    (hz : 0 < z.re) :
    (G (1 + z) - A) / (1 + z) = ∫ u in Ioi (0 : ℝ), phi b A u * cexp (-z * u) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hz1 : 1 + z ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hre : (-z).re < 0 := by simpa using hz
  have hi : IntegrableOn (fun u : ℝ => cexp (-z * u)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hre 0
  have hi1 : IntegrableOn
      (fun u : ℝ => ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u)) (Ioi 0) := by
    refine Integrable.bdd_mul (c := C) hi
      (Complex.measurable_ofReal.comp (meas_main hb)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact S_exp_bound hb hC u
  have hi2 : IntegrableOn (fun u : ℝ => (A : ℂ) * cexp (-z * u)) (Ioi 0) := hi.const_mul _
  have hsplit : ∫ u in Ioi (0 : ℝ), phi b A u * cexp (-z * u) =
      (∫ u in Ioi (0 : ℝ), ((S b (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * cexp (-z * u)) - A / z := by
    have h2 : ∫ u in Ioi (0 : ℝ), (A : ℂ) * cexp (-z * u) = A / z := by
      rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp
    rw [← h2, ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [phi]
    push_cast
    ring
  rw [hsplit, hG (1 + z) (by simpa using hz), lseries_eq hb hC hz]
  have : (1 + z - 1) = z := by ring
  rw [this]
  field_simp
  ring

theorem cont {G' : ℂ → ℂ} (hG : ContinuousOn G' {s : ℂ | 1 ≤ s.re}) (A : ℝ) :
    ContinuousOn (fun z : ℂ => (G' (1 + z) - A) / (1 + z)) {z | 0 ≤ z.re} := by
  have hm : MapsTo (fun z : ℂ => 1 + z) {z | 0 ≤ z.re} {s : ℂ | 1 ≤ s.re} := fun z hz => by
    simpa using hz
  have h1 : ContinuousOn (fun z : ℂ => 1 + z) {z | 0 ≤ z.re} := by fun_prop
  refine ((hG.comp h1 hm).sub continuousOn_const).div h1 fun z hz h => ?_
  have := congrArg Complex.re h
  have hz' : 0 ≤ z.re := hz
  simp at this
  linarith

end WienerIkeharaTauberian

theorem wI (h1 : Lap) (h2 : TauberianTheorem) : WienerIkeharaChebyshev := by
  intro b A C G hb hC hGc hG
  have hT := h2 (WienerIkeharaTauberian.S b) A C (WienerIkeharaTauberian.S_mono hb) (WienerIkeharaTauberian.S_nonneg hb)
    (fun x hx => WienerIkeharaTauberian.S_le hb hC (by linarith))
    (fun ψ hψ => h1 (WienerIkeharaTauberian.phi b A) (fun z => (G (1 + z) - A) / (1 + z)) (C + |A|)
      (WienerIkeharaTauberian.phi_meas hb) (WienerIkeharaTauberian.phi_bound hb hC) (WienerIkeharaTauberian.cont hGc A)
      (fun z hz => WienerIkeharaTauberian.lap_eq hb hC hG hz) ψ hψ)
  have := hT.comp tendsto_natCast_atTop_atTop
  refine this.congr fun X => ?_
  simp [WienerIkeharaTauberian.S, Nat.floor_natCast]

end ArtinSatoTate
end
end
section
open Filter Topology Finset
noncomputable section
namespace ArtinSatoTate
namespace Pn

lemma log_split {x p δ : ℝ} (hδ : 0 ≤ δ) (hp : 1 ≤ p) (hpx : p ≤ x) :
    Real.log x - Real.log p ≤ δ * Real.log x + (if p ≤ x ^ (1 - δ) then Real.log x else 0) := by
  have hx : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp
  split_ifs with h
  · nlinarith [mul_nonneg hδ hlx]
  · push Not at h
    have := Real.log_lt_log (Real.rpow_pos_of_pos hx _) h
    rw [Real.log_rpow hx] at this
    nlinarith

lemma card_le (X : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    (((Nat.primesLE X).filter (fun p : ℕ => (p : ℝ) ≤ Z)).card : ℝ) ≤ Z := by
  have hsub : (Nat.primesLE X).filter (fun p : ℕ => (p : ℝ) ≤ Z) ⊆ Finset.Icc 1 ⌊Z⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.one_lt_of_mem_primesLE hp.1).le, Nat.le_floor hp.2⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h2 : ((((Nat.primesLE X).filter (fun p : ℕ => (p : ℝ) ≤ Z)).card : ℕ) : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by
    exact_mod_cast (by omega)
  exact h2.trans (Nat.floor_le hZ)

lemma key (u : ℕ → ℂ) (K δ : ℝ) (hu : ∀ p, ‖u p‖ ≤ K) (hδ : 0 ≤ δ) (X : ℕ) (hX : 1 ≤ X) :
    ‖∑ p ∈ Nat.primesLE X, u p‖ * Real.log X ≤ ‖∑ p ∈ Nat.primesLE X, u p * Real.log p‖ +
      K * (δ * Real.log X * Nat.primeCounting X + Real.log X * (X : ℝ) ^ (1 - δ)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hu 0)
  have hX0 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hlx : 0 ≤ Real.log X := Real.log_nonneg hX0
  have e : (∑ p ∈ Nat.primesLE X, u p) * (Real.log X : ℂ) = ∑ p ∈ Nat.primesLE X, u p * Real.log p +
      ∑ p ∈ Nat.primesLE X, u p * ((Real.log X - Real.log p : ℝ) : ℂ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  have b : ‖∑ p ∈ Nat.primesLE X, u p * ((Real.log X - Real.log p : ℝ) : ℂ)‖ ≤
      K * (δ * Real.log X * Nat.primeCounting X + Real.log X * (X : ℝ) ^ (1 - δ)) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ p ∈ Nat.primesLE X, ‖u p * ((Real.log X - Real.log p : ℝ) : ℂ)‖ ≤
        K * (δ * Real.log X + (if (p : ℝ) ≤ (X : ℝ) ^ (1 - δ) then Real.log X else 0)) := by
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le
      have hpX : (p : ℝ) ≤ X := by exact_mod_cast Nat.le_of_mem_primesLE hp
      have h0 : 0 ≤ Real.log X - Real.log p :=
        sub_nonneg.2 (Real.log_le_log (by linarith) hpX)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      exact mul_le_mul (hu p) (log_split hδ hp1 hpX) h0 hK
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_le X ((X : ℝ) ^ (1 - δ)) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this hlx]
  calc ‖∑ p ∈ Nat.primesLE X, u p‖ * Real.log X
      = ‖(∑ p ∈ Nat.primesLE X, u p) * (Real.log X : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlx]
    _ ≤ _ := by rw [e]; exact (norm_add_le _ _).trans (by linarith)

end Pn
end ArtinSatoTate
end
end
section
open Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinSatoTate
namespace Pn

lemma lSeriesSummable_of_norm_le_log (f : ℕ → ℂ) (K : ℝ) (hf : ∀ m, ‖f m‖ ≤ K * Real.log m) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s := by
  obtain ⟨x, h1, h2⟩ := exists_between hs
  refine LSeriesSummable_of_isBigO_rpow h2 ?_
  have a : f =O[atTop] fun m : ℕ => Real.log m := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    rw [Real.norm_of_nonneg this]
    exact hf m
  have b : (fun m : ℕ => Real.log m) =O[atTop] fun m : ℕ => (m : ℝ) ^ (x - 1) :=
    ((isLittleO_log_rpow_atTop (by linarith : 0 < x - 1)).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
  exact a.trans b

lemma lseries_conj (a : ℕ → ℂ) (s : ℂ) :
    LSeries (fun m => conj (a m)) s = conj (LSeries a (conj s)) := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  refine tsum_congr fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm, map_div₀]
    congr 1
    rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne), Complex.conj_conj,
      Complex.conj_natCast]

lemma sum_norm_le (m : Multiset ℂ) (h : ∀ a ∈ m, ‖a‖ ≤ 1) : ‖m.sum‖ ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    exact (norm_add_le _ _).trans (by linarith)

end Pn
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace ArtinSatoTate
namespace WeylEquidistribution

lemma sqrt_part (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    √(4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [this, Real.sqrt_sq (by positivity)]

lemma cos_int (n : ℕ) (hn : n ≠ 0) : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hn']
  simp [Real.sin_nat_mul_pi]

lemma prod_sin (k : ℕ) (θ : ℝ) : 2 * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin θ) =
    Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ) := by
  have h1 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
  have h2 : ((k + 2 : ℕ) : ℝ) * θ = ((k : ℝ) + 1) * θ + θ := by push_cast; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

lemma subst_eq (k : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    ((Polynomial.Chebyshev.S ℝ k).eval (2 * Real.cos θ) *
      (1 / (2 * Real.pi) * √(4 - (2 * Real.cos θ) ^ 2))) * (2 * Real.sin θ) =
    1 / Real.pi * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := by
  have hS := Polynomial.Chebyshev.S_two_mul_real_cos θ (k : ℤ)
  have hp := Real.pi_ne_zero
  rw [← prod_sin, sqrt_part θ h0 h1]
  push_cast at hS
  rw [← hS]
  field_simp

theorem orth : Orth := by
  intro k
  set G : ℝ → ℝ := fun t => (Polynomial.Chebyshev.S ℝ k).eval t * (1 / (2 * Real.pi) * √(4 - t ^ 2))
    with hG
  have hGc : Continuous G := by
    rw [hG]; fun_prop
  have key := intervalIntegral.integral_comp_mul_deriv (a := Real.pi) (b := 0)
    (f := fun θ => 2 * Real.cos θ) (f' := fun θ => -(2 * Real.sin θ)) (g := G)
    (fun x _ => (Real.hasDerivAt_cos x).const_mul 2 |>.congr_deriv (by ring))
    (by fun_prop) hGc
  simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one] at key
  have e1 : (2 : ℝ) * -1 = -2 := by norm_num
  have hI : ∫ θ in (0 : ℝ)..Real.pi, G (2 * Real.cos θ) * (2 * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi,
        1 / Real.pi * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    exact subst_eq k θ hθ.1 hθ.2
  have hL : ∫ θ in (Real.pi : ℝ)..0, (G ∘ fun θ => 2 * Real.cos θ) θ * -(2 * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, G (2 * Real.cos θ) * (2 * Real.sin θ) := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp
  have hm : ∫ u in (-2 : ℝ)..2, G u = ∫ θ in (0 : ℝ)..Real.pi,
      1 / Real.pi * (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) := by
    rw [← hI, ← hL]
    simpa using key.symm
  show ∫ u in (-2 : ℝ)..2, G u = _
  rw [hm, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    cos_int (k + 2) (by omega)]
  split_ifs with h
  · subst h
    simp [Real.pi_ne_zero]
  · rw [cos_int k h]; simp

end WeylEquidistribution
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Polynomial
noncomputable section
namespace ArtinSatoTate
namespace WeylEquidistribution

def w (t : ℝ) : ℝ := 1 / (2 * Real.pi) * √(4 - t ^ 2)

lemma w_cont : Continuous w := by unfold w; fun_prop

lemma w_nonneg (t : ℝ) : 0 ≤ w t := by unfold w; positivity

def mu (f : ℝ → ℝ) : ℝ := ∫ t in (-2 : ℝ)..2, f t * w t

lemma mu_S (k : ℕ) : mu (fun t => (Chebyshev.S ℝ k).eval t) = if k = 0 then 1 else 0 := orth k

lemma mu_one : mu (fun _ => 1) = 1 := by
  simpa using mu_S 0

lemma mu_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mu (fun t => f t + g t) = mu f + mu g := by
  unfold mu
  simp only [add_mul]
  exact intervalIntegral.integral_add ((hf.mul w_cont).intervalIntegrable _ _)
    ((hg.mul w_cont).intervalIntegrable _ _)

lemma mu_smul (c : ℝ) (f : ℝ → ℝ) : mu (fun t => c * f t) = c * mu f := by
  unfold mu
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

lemma mu_const (c : ℝ) : mu (fun _ => c) = c := by
  simpa [mu_one] using mu_smul c (fun _ => 1)

lemma mu_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (-2 : ℝ) 2, f t ≤ g t) : mu f ≤ mu g := by
  apply intervalIntegral.integral_mono_on (by norm_num) ((hf.mul w_cont).intervalIntegrable _ _)
    ((hg.mul w_cont).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_right (h t ht) (w_nonneg t)

def W : Submodule ℝ ℝ[X] := Submodule.span ℝ (range fun k : ℕ => Chebyshev.S ℝ (k : ℤ))

lemma S_mem (k : ℕ) : Chebyshev.S ℝ (k : ℤ) ∈ W := Submodule.subset_span ⟨k, rfl⟩

lemma X_mul_S (k : ℕ) : X * Chebyshev.S ℝ (k : ℤ) ∈ W := by
  cases k with
  | zero => simpa using S_mem 1
  | succ k =>
    have h := Chebyshev.S_add_two ℝ (k : ℤ)
    have : X * Chebyshev.S ℝ ((k + 1 : ℕ) : ℤ) =
        Chebyshev.S ℝ ((k + 2 : ℕ) : ℤ) + Chebyshev.S ℝ (k : ℤ) := by
      push_cast
      rw [h]; ring
    rw [this]
    exact W.add_mem (S_mem _) (S_mem _)

lemma X_mul_mem {p : ℝ[X]} (hp : p ∈ W) : X * p ∈ W := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    exact X_mul_S k
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact W.add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact W.smul_mem c ha

lemma X_pow_mem (n : ℕ) : (X : ℝ[X]) ^ n ∈ W := by
  induction n with
  | zero => simpa using S_mem 0
  | succ n ih => rw [pow_succ']; exact X_mul_mem ih

lemma all_mem (p : ℝ[X]) : p ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact W.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    exact W.smul_mem a (X_pow_mem n)

end WeylEquidistribution
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Polynomial
noncomputable section
namespace ArtinSatoTate
namespace WeylEquidistribution

def cl (s : ℝ) : ℝ := max 0 (min 1 s)

lemma cl_cont : Continuous cl := by unfold cl; fun_prop

lemma cl_nonneg (s : ℝ) : 0 ≤ cl s := le_max_left _ _

lemma cl_le_one (s : ℝ) : cl s ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cl_of_one_le {s : ℝ} (h : 1 ≤ s) : cl s = 1 := by simp [cl, h]

lemma cl_of_nonpos {s : ℝ} (h : s ≤ 0) : cl s = 0 := by
  unfold cl
  exact max_eq_left ((min_le_right _ _).trans h)

lemma cl_lim (c s : ℝ) (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => cl (c + n * s)) atTop (𝓝 (if 0 < s then 1 else 0)) := by
  split_ifs with h
  · obtain ⟨N, hN⟩ := exists_nat_gt ((1 - c) / s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 - c < n * s := (div_lt_iff₀ h).1 (hN.trans_le hn')
    exact (cl_of_one_le (by linarith)).symm
  · have h' : 0 < -s := by
      have := lt_of_le_of_ne (not_lt.1 h) hs
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (c / -s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : c < n * -s := (div_lt_iff₀ h').1 (hN.trans_le hn')
    exact (cl_of_nonpos (by linarith)).symm

def e (α β t : ℝ) : ℝ := min (t - α) (β - t)

lemma e_cont (α β : ℝ) : Continuous (e α β) := by unfold e; fun_prop

lemma mu_lim {α β : ℝ} (h1 : -2 ≤ α) (h2 : α ≤ β) (h3 : β ≤ 2) (c : ℝ) :
    Tendsto (fun n : ℕ => mu (fun t => cl (c + n * e α β t))) atTop (𝓝 (∫ t in α..β, w t)) := by
  have hc : ∀ n : ℕ, Continuous fun t => cl (c + n * e α β t) * w t := fun n =>
    (cl_cont.comp (continuous_const.add (continuous_const.mul (e_cont α β)))).mul w_cont
  have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := (-2 : ℝ)) (b := 2) (l := atTop) (f := (Ioc α β).indicator w)
    (F := fun (n : ℕ) t => cl (c + n * e α β t) * w t) w
    (Eventually.of_forall fun n => (hc n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cl_nonneg _) (w_nonneg t))]
      exact mul_le_of_le_one_left (w_nonneg t) (cl_le_one _))
    (w_cont.intervalIntegrable _ _)
    (by
      filter_upwards [((Set.finite_singleton β).insert α).countable.ae_notMem volume] with t ht _
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
      have hne : e α β t ≠ 0 := by
        unfold e
        rcases min_choice (t - α) (β - t) with h | h <;> rw [h]
        · exact sub_ne_zero.2 ht.1
        · exact sub_ne_zero.2 (Ne.symm ht.2)
      have := (cl_lim c _ hne).mul_const (w t)
      convert this using 2
      by_cases hm : t ∈ Ioc α β
      · have hp : 0 < e α β t := by
          refine lt_min (by linarith [hm.1]) (lt_of_le_of_ne (by linarith [hm.2]) ?_)
          exact fun h => ht.2 (by linarith)
        simp [hm, hp]
      · have hp : ¬ 0 < e α β t := by
          intro hp
          have a1 := (lt_min_iff.1 hp).1
          have a2 := (lt_min_iff.1 hp).2
          exact hm ⟨by linarith, by linarith⟩
        simp [hm, hp])
  have hE : ∫ t in (-2 : ℝ)..2, (Ioc α β).indicator w t = ∫ t in α..β, w t := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le h2,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.2]
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hE] at hT
  exact hT

end WeylEquidistribution
end ArtinSatoTate
end
end
section
open Filter Topology MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap
noncomputable section

theorem ArtinSatoTate.lap : ArtinSatoTate.Lap := by
  intro φ G C hφ hC hGc hG ψ hψ
  have key : ∀ y : ℝ, ∫ u in Ioi (0 : ℝ), φ u * 𝓕 (ψ : ℝ → ℂ) (u - y) =
      ∫ t : ℝ, (ψ t * G (2 * Real.pi * t * I)) * ArtinSatoTate.LaplaceFourierPhase.ph t (-y) := fun y => by
    refine tendsto_nhds_unique (ArtinSatoTate.LaplaceFourierPhase.limL φ C hφ hC ψ y) ?_
    refine (ArtinSatoTate.LaplaceFourierPhase.tendsto_integral_schwartz_vertical_line G hGc ψ hψ y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ArtinSatoTate.LaplaceFourierPhase.fubini_integral_laplace_mul_fourier_eq φ G C hφ hC hG ψ hε y).symm
  exact (ArtinSatoTate.LaplaceFourierPhase.rl fun t => ψ t * G (2 * Real.pi * t * I)).congr fun y => (key y).symm

end
end
section
open Filter Topology
noncomputable section
namespace ArtinSatoTate

theorem tauberianTheorem_holds : TauberianTheorem := by
  intro S A C hS hS0 hSC T
  refine ((TauberianKernels.tendsto_mul_exp_neg_of_fourier_kernel S A C hS hS0 hSC T).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [Function.comp, Real.exp_log hx, Real.exp_neg, div_eq_mul_inv]

end ArtinSatoTate

end
end
