import ForMathlib.NumberTheory.NumberField.IdealCount
import ForMathlib.NumberTheory.NumberField.IdealFactorization
import ForMathlib.NumberTheory.HeckeCharacter.Defs
import ForMathlib.NumberTheory.LSeries.EulerProductMonomials

noncomputable section
namespace HeckeLFunction
open NumberField IsDedekindDomain AlgebraicNumberTheory AnalyticNumberTheory
open HeckeCharacter
open scoped Classical nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

theorem summable_absNorm_rpow_neg (σ : ℝ) (hσ : 1 < σ) :
    Summable fun J : Ideal (𝓞 K) => (Ideal.absNorm J : ℝ) ^ (-σ) := by
  have h : Summable fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-σ) :=
    (summable_and_tsum_absNorm_rpow_eq_dedekindZeta σ hσ).1
  refine (Subtype.val_injective.summable_iff fun J hJ => ?_).1 h
  have : J = 0 := by
    by_contra h0
    exact hJ ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.2 h0⟩, rfl⟩
  simp [this, Real.zero_rpow (by linarith : -σ ≠ 0)]

def idealTerm (ψ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun J := ψ J * (Ideal.absNorm J : ℂ) ^ (-s)
  map_zero' := by rw [map_zero, zero_mul]
  map_one' := by rw [map_one, map_one, Nat.cast_one, Complex.one_cpow, one_mul]
  map_mul' A B := by
    rw [map_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem idealTerm_apply (ψ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) (J : Ideal (𝓞 K)) :
    idealTerm ψ s J = ψ J * (Ideal.absNorm J : ℂ) ^ (-s) := rfl

theorem norm_idealTerm_le (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) {s : ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hs : σ ≤ s.re) (J : Ideal (𝓞 K)) : ‖idealTerm ψ s J‖ ≤ (Ideal.absNorm J : ℝ) ^ (-σ) := by
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [map_zero, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn : 0 < Ideal.absNorm J := absNorm_pos_of_ne_bot hJ
  rw [idealTerm_apply, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  refine (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (h J)).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

theorem summable_norm_idealTerm (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable fun J => ‖idealTerm ψ s J‖ :=
  (summable_absNorm_rpow_neg s.re hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun J => norm_idealTerm_le ψ h hs le_rfl J

theorem hasSum_LSeries_normCoeff (ψ : Ideal (𝓞 K) →*₀ ℂ) (h : ∀ J, ‖ψ J‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (normCoeff ψ) s ∧
      HasSum (fun J : Ideal (𝓞 K) => ψ J * (Ideal.absNorm J : ℂ) ^ (-s)) (LSeries (normCoeff ψ) s) := by
  have hsum := (summable_norm_idealTerm ψ h hs).of_norm.hasSum
  have h2 := hasSum_normCoeff_mul (g := fun n => (n : ℂ) ^ (-s)) hsum
  simp only [← LSeries.term_def₀ (normCoeff_zero ψ)] at h2
  exact ⟨h2.summable, by rwa [LSeries, h2.tsum_eq]⟩

end HeckeLFunction
