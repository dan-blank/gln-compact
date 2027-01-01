import AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount
import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ParameterOrderOfZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem right_translate_mem_induced {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (y₀ : GL (Fin n) 𝕜) : (fun x => f (x * y₀)) ∈ NormalisedPrincipalSeries L := by
  refine ⟨fun g => ?_, fun y t g hy => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := hf.1 g
    refine ⟨fun x => Φ (Matrix.of x * y₀.val), ?_, fun h => ?_⟩
    · refine h1.comp (ContDiff.contDiffOn ?_) ?_
      · refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply]
        exact ContDiff.sum fun c _ => (contDiff_apply_apply ℝ 𝕜 a c).mul contDiff_const
      · intro x hx
        show (Matrix.of (Matrix.of x * y₀.val)).det ≠ 0
        have : (Matrix.of (Matrix.of x * y₀.val)) = Matrix.of x * y₀.val := rfl
        rw [this, Matrix.det_mul]
        refine mul_ne_zero hx ?_
        exact (Matrix.isUnit_iff_isUnit_det _).1 y₀.isUnit |>.ne_zero
    · have := h2 (h * y₀)
      simp only [MonoidHom.id_apply] at this ⊢
      rw [mul_assoc, this]; rfl
  · show f (y * dg t * g * y₀) = _ * f (g * y₀)
    rw [mul_assoc]; exact hf.2 y t _ hy
end

end GeneralLinearForms.Proofs₂.ParameterOrderOfZero
