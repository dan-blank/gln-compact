import AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.Defs
import AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.IdentityTheoremCuspForms

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

variable {lq h k : ℂ → ℂ} {N : ℕ} {p q : ℂ⟦X⟧}
theorem HasExponentialExpansion.mul (a : HasExponentialExpansion lq N h p) (b : HasExponentialExpansion lq N k q) : HasExponentialExpansion lq N (fun w => h w * k w) (p * q) := by
  exact ⟨fun t ht => (series_value_cauchy_product (a.1 t ht).hasSum (b.1 t ht).hasSum).summable,
    fun w hw => series_value_cauchy_product (a.2 w hw) (b.2 w hw)⟩
theorem HasExponentialExpansion.const (c : ℂ) : HasExponentialExpansion lq N (fun _ => c) (C c) := by
  have key : ∀ z : ℂ, HasSum (fun j => coeff j (C c : ℂ⟦X⟧) * z ^ j) c := fun z => by
    have := hasSum_single (f := fun j => coeff j (C c : ℂ⟦X⟧) * z ^ j) 0 (fun j hj => by simp [coeff_C, hj])
    simpa using this
  exact ⟨fun t _ => (key t).summable, fun w _ => key _⟩
theorem HasQExpansion₂.lim (a : HasQExpansion₂ N h p) (hN : N ≠ 0) : Tendsto (fun τ : ℍ => h τ) atImInfty (𝓝 (constantCoeff p)) ∧
    ∀ c > 0, ∃ B, ∀ τ : ℍ, c ≤ τ.im → ‖h τ‖ ≤ B := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hπN : 0 < π / N := div_pos Real.pi_pos hN'
  have hq : ∀ τ : ℍ, ‖exp (π * I * (τ : ℂ) / N)‖ = Real.exp (-(π / N) * τ.im) := by
    intro τ; rw [Complex.norm_exp]; congr 1
    simp [Complex.div_natCast_re, Complex.mul_re]; ring
  have hr : ∀ c : ℝ, 0 < c → 0 < Real.exp (-(π / N) * c) ∧ Real.exp (-(π / N) * c) < 1 := fun c hc =>
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by nlinarith)⟩
  have hle : ∀ c : ℝ, ∀ τ : ℍ, c ≤ τ.im → ‖exp (π * I * (τ : ℂ) / N)‖ ≤ Real.exp (-(π / N) * c) := by
    intro c τ h; rw [hq]; exact Real.exp_le_exp.2 (by nlinarith)
  have est : ∀ c : ℝ, 0 < c → ∀ τ : ℍ, c ≤ τ.im → ‖h τ - constantCoeff p‖ ≤
      ‖exp (π * I * (τ : ℂ) / N)‖ * ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * c) ^ j :=
    fun c hc τ hτ => power_series_tail_estimate (summable_of_radius_one a.1 (hr c hc).1.le (hr c hc).2) (hle c τ hτ) (a.2 τ τ.2)
  have hT : ∀ c : ℝ, 0 ≤ ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * c) ^ j :=
    fun c => tsum_nonneg fun j => by positivity
  have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
  refine ⟨?_, fun c hc => ⟨‖constantCoeff p‖ + Real.exp (-(π / N) * c) *
    ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * c) ^ j, fun τ hτ => ?_⟩⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun τ : ℍ => Real.exp (-(π / N) * τ.im) *
        ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * 1) ^ j) atImInfty (𝓝 0) := by
      rw [show (0 : ℝ) = 0 * ∑' j, ‖coeff (j + 1) p‖ * Real.exp (-(π / N) * 1) ^ j by ring]
      exact (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg (by linarith))).mul_const _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [him.eventually_ge_atTop 1] with τ hτ
    rw [← hq]; exact est 1 one_pos τ hτ
  · have := est c hc τ hτ
    have h2 := mul_le_mul_of_nonneg_right (hle c τ hτ) (hT c)
    have h3 := norm_le_insert' (h τ) (constantCoeff p)
    linarith
theorem van (k : ℕ) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F LambdaComplexDomain) (hT : ∀ τ ∈ LambdaComplexDomain, F (τ + 1) = F τ)
    (hS : ∀ τ ∈ LambdaComplexDomain, F (-1 / τ) = τ ^ k * F τ) (l : Tendsto (fun τ : ℍ => F τ) atImInfty (𝓝 0))
    (hk : k < 12 ∨ k = 12 ∧ ∃ τ ∈ LambdaComplexDomain, F τ = 0) : ∀ τ ∈ LambdaComplexDomain, F τ = 0 := by
  obtain ⟨f, hf⟩ := level_one_cusp_form_of_transformation k F hF hT hS l
  have key : f = 0 := by
    rcases hk with hk | ⟨rfl, τ0, hτ0, hz⟩
    · exact (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk))) f
    · obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
      have hΔ := ModularForm.discriminant_ne_zero (UpperHalfPlane.mk τ0 hτ0)
      have h1 : (c • CuspForm.discriminant) (UpperHalfPlane.mk τ0 hτ0) = 0 := by
        rw [hc, hf]; simpa using hz
      have h2 : c * ModularForm.discriminant (UpperHalfPlane.mk τ0 hτ0) = 0 := by simpa using h1
      have hc0 : c = 0 := (mul_eq_zero.1 h2).resolve_right hΔ
      rw [← hc, hc0, zero_smul]
  intro τ hτ
  have := hf (UpperHalfPlane.mk τ hτ)
  rw [key] at this
  simpa using this.symm


end MumfordTateTateForms.Q.Le
