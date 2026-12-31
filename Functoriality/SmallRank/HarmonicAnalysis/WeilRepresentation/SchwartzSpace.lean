import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinDefs
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
open MeasureTheory Filter Topology Matrix SchwartzMap
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem norm_iteratedFDeriv_complex_exp (i : ℕ) (z : ℂ) : ‖iteratedFDeriv ℝ i Complex.exp z‖ = ‖Complex.exp z‖ := by
  rw [← (Complex.contDiff_exp (𝕜 := ℂ) (n := i)).contDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
theorem exp_bd {f : V → ℂ} (hf : f.HasTemperateGrowth) (m : ℕ) : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x,
    ‖iteratedFDeriv ℝ m (Complex.exp ∘ f) x‖ ≤ C * (1 + ‖x‖) ^ k * ‖Complex.exp (f x)‖ := by
  obtain ⟨k, C, c0, h⟩ := hf.norm_iteratedFDeriv_le_uniform m
  refine ⟨k * m, m.factorial * (1 + C) ^ m, by positivity, fun x => ?_⟩
  have o : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
  refine (norm_iteratedFDeriv_comp_le (Complex.contDiff_exp (𝕜 := ℝ)) hf.1 (by exact_mod_cast le_top) x
    (fun i _ => (norm_iteratedFDeriv_complex_exp i _).le) (D := (1 + C) * (1 + ‖x‖) ^ k) fun i h1 h2 => (h i h2 x).trans
      (le_trans (by gcongr; linarith) (le_self_pow₀ (by nlinarith) (by omega)))).trans_eq ?_
  rw [mul_pow, pow_mul]; ring
theorem hasTemperateGrowth_exp_mul_I₂ {f : V → ℝ} (hf : f.HasTemperateGrowth) : (fun x => Complex.exp (f x * Complex.I)).HasTemperateGrowth := by
  have t : (fun x => (f x : ℂ) * Complex.I).HasTemperateGrowth :=
    (Function.Complex.hasTemperateGrowth_ofReal.comp hf).mul (.const _)
  refine ⟨(Complex.contDiff_exp (𝕜 := ℝ)).comp t.1, fun m => ?_⟩
  obtain ⟨k, C, -, h⟩ := exp_bd t m
  exact ⟨k, C, fun x => by simpa [Function.comp_def] using h x⟩
variable {n : ℕ}
theorem hasTemperateGrowth_apply (i : Fin n) : (fun x : Fin n → ℝ => x i).HasTemperateGrowth :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasTemperateGrowth
def gauss (n : ℕ) {c : ℝ} (hc : 0 < c) : 𝓢(Fin n → ℝ, ℂ) :=
  have t : (fun x : Fin n → ℝ => ((-c * ∑ i, x i * x i : ℝ) : ℂ)).HasTemperateGrowth :=
    Function.Complex.hasTemperateGrowth_ofReal.comp (((Function.HasTemperateGrowth.const _).mul
      (by simpa [Finset.sum_fn] using Function.HasTemperateGrowth.sum (s := Finset.univ) fun i _ => (hasTemperateGrowth_apply i).mul (hasTemperateGrowth_apply i))))
  { toFun := fun x => Complex.exp (-c * ∑ i, x i * x i : ℝ)
    smooth' := (Complex.contDiff_exp (𝕜 := ℝ)).comp t.1
    decay' := fun k m => by
      obtain ⟨l, C, c0, h⟩ := exp_bd t m
      refine ⟨C * ((k + l).factorial * Real.exp c / c ^ (k + l)) * Real.exp c, fun x => ?_⟩
      have x0 := norm_nonneg x
      have s : ‖x‖ * ‖x‖ ≤ ∑ i, x i * x i := by
        rw [← Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))]
        refine mul_self_le_mul_self x0 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_)
        rw [sq]; exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      have p := Real.pow_div_factorial_le_exp (c * (1 + ‖x‖)) (by positivity) (k + l)
      rw [mul_pow, div_le_iff₀ (by positivity)] at p
      have e : Real.exp (c * (1 + ‖x‖)) * Real.exp (-c * ∑ i, x i * x i) ≤ Real.exp c * Real.exp c := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith [mul_nonneg hc.le (sq_nonneg (‖x‖ - 1)), mul_nonneg hc.le x0]
      calc _ ≤ (1 + ‖x‖) ^ k * (C * (1 + ‖x‖) ^ l * Real.exp (-c * ∑ i, x i * x i)) := by
            have := h x
            rw [Complex.norm_exp_ofReal] at this
            gcongr; · linarith
            · exact this
        _ = C * (c ^ (k + l) * (1 + ‖x‖) ^ (k + l) * Real.exp (-c * ∑ i, x i * x i)) / c ^ (k + l) := by
            rw [pow_add (1 + ‖x‖)]; field_simp
        _ ≤ C * (Real.exp (c * (1 + ‖x‖)) * (k + l).factorial * Real.exp (-c * ∑ i, x i * x i)) / c ^ (k + l) := by gcongr
        _ = C * ((k + l).factorial * (Real.exp (c * (1 + ‖x‖)) * Real.exp (-c * ∑ i, x i * x i))) / c ^ (k + l) := by ring
        _ ≤ C * ((k + l).factorial * (Real.exp c * Real.exp c)) / c ^ (k + l) := by gcongr
        _ = _ := by ring }
theorem gauss_apply {c : ℝ} (hc : 0 < c) (x) : gauss n hc x = Complex.exp (-c * ∑ i, x i * x i : ℝ) := rfl
end LocalHarmonicAnalysis.RealWeilRepresentation
