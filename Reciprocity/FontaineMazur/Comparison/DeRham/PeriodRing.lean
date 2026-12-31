import Reciprocity.FontaineMazur.DeRham.Statement
import PadicHodgeTheory.PeriodRings.AlgebraicClosureEmbedding

open WittVector Filter Topology
open AdicCompletion (evalₐ)

noncomputable section

namespace FontaineMazurTheory.Checks.DeRhamExamples

variable (p : ℕ) [hp : Fact p.Prime]

variable {p}

theorem mem_padicComplexInt {x : ℂ_[p]} : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm

theorem isIntegral_iff_norm {x : PadicAlgCl p} : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  refine Iff.trans ⟨fun h n => ?_, fun h => ?_⟩ (spectralValue_le_one_iff hm).symm
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] h, Polynomial.coeff_map]
    exact PadicInt.norm_le_one _
  · obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩) hm
    refine ⟨q, hq', ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], hq]
    exact minpoly.aeval ℚ_[p] x

theorem pow_dvd_iff_norm {K T : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [SetLike T K] [SubringClass T K]
    {O : T} (hO : ∀ {x}, x ∈ O ↔ ‖x‖ ≤ 1) (n : ℕ) (x : O) : (p : O) ^ n ∣ x ↔ ‖(x : K)‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have h : ‖(p : K) ^ n‖ = (p : ℝ)⁻¹ ^ n := by
    rw [norm_pow, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
  have h0 : (p : K) ^ n ≠ 0 := norm_ne_zero_iff.1 (by simp [h, hp.out.ne_zero])
  rw [← h]
  constructor
  · rintro ⟨y, rfl⟩
    simpa using mul_le_of_le_one_right (norm_nonneg ((p : K) ^ n)) (hO.1 y.2)
  · exact fun hx => ⟨⟨x / p ^ n, hO.2 (by rw [norm_div]; exact div_le_one_of_le₀ hx (norm_nonneg _))⟩,
      Subtype.ext (by simp [mul_div_cancel₀ _ h0])⟩

theorem inv_prime_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)

scoped instance instFactNotIsUnitSubtypePadicComplexMemValuationSubringPadicComplexIntCast : Fact ¬ IsUnit (p : 𝓞_ℂ_[p]) := ⟨fun h => (inv_prime_lt_one (p := p)).not_ge <| by
  simpa using (pow_dvd_iff_norm (p := p) mem_padicComplexInt 1 1).1 (h.pow 1).dvd⟩

scoped instance instIsAdicCompleteSubtypePadicComplexMemValuationSubringPadicComplexIntSpanSingletonSetCast : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := by
  have key (n : ℕ) (x y : 𝓞_ℂ_[p]) : x ≡ y [SMOD (Ideal.span {(p : 𝓞_ℂ_[p])} ^ n • ⊤ : Ideal 𝓞_ℂ_[p])] ↔
      dist (x : ℂ_[p]) y ≤ (p : ℝ)⁻¹ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      dist_eq_norm]
    exact pow_dvd_iff_norm mem_padicComplexInt n (x - y)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_prime_lt_one (p := p))
  refine { haus' := fun x h => ?_, prec' := fun f h => ?_ }
  · exact Subtype.ext (dist_le_zero.1 (ge_of_tendsto' hlim fun n => (key _ _ _).1 (h n)))
  · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => (f n : ℂ_[p])) _
      (fun n m hle => (key _ _ _).1 (h hle)) hlim)
    exact ⟨⟨y, mem_padicComplexInt.2 (le_of_tendsto' hy.norm fun n => mem_padicComplexInt.1 (f n).2)⟩,
      fun n => (key _ _ _).2 (le_of_tendsto (tendsto_const_nhds.dist hy)
        ((eventually_ge_atTop n).mono fun m hle => (key _ _ _).1 (h hle)))⟩

variable (p)

end FontaineMazurTheory.Checks.DeRhamExamples
