import AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.SeriesInverses

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm SlashInvariantForm in
theorem level_one_cusp_form_of_transformation (k : ℕ) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F LambdaComplexDomain) (hT : ∀ τ ∈ LambdaComplexDomain, F (τ + 1) = F τ)
    (hS : ∀ τ ∈ LambdaComplexDomain, F (-1 / τ) = τ ^ k * F τ) (l : Tendsto (fun τ : ℍ => F τ) atImInfty (𝓝 0)) :
    ∃ f : CuspForm 𝒮ℒ (k : ℤ), ∀ τ : ℍ, f τ = F τ := by
  have hSf : ((fun τ : ℍ => F τ) ∣[(k : ℤ)] ModularGroup.S) = fun τ : ℍ => F τ := by
    ext τ
    have e : F (-(τ : ℂ)⁻¹) * ((τ : ℂ) ^ k)⁻¹ = F τ := by
      have := hS τ τ.im_pos
      rw [neg_div, one_div] at this
      rw [this]; field_simp [τ.ne_zero]
    rw [SL_slash_apply, UpperHalfPlane.modular_S_smul]
    simpa [denom, ModularGroup.S] using e
  have hTf : ((fun τ : ℍ => F τ) ∣[(k : ℤ)] ModularGroup.T) = fun τ : ℍ => F τ := by
    ext τ
    rw [SL_slash_apply, denom, UpperHalfPlane.modular_T_smul, ModularGroup.T]
    have := hT τ τ.im_pos
    simp [add_comm, this]
  refine ⟨{ toFun := fun τ : ℍ => F τ
            slash_action_eq' := fun A hA => by
              obtain ⟨A, rfl⟩ := hA
              exact slash_action_generators_SL2Z hSf hTf A
            holo' := by
              rw [UpperHalfPlane.mdifferentiable_iff]
              refine hF.congr fun z hz => ?_
              simp [ofComplex_apply_of_im_pos hz]
            zero_at_cusps' := fun {c} hc => by
              rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
              rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
              intro γ _
              rw [slash_action_generators_SL2Z hSf hTf]
              exact l }, fun τ => rfl⟩

end MumfordTateTateForms.Q.Le
