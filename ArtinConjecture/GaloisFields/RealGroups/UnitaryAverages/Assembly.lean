import ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.UnitaryAveraging
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ScalarMultipleStability
open ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem unitaryFinite_smul {N : ℕ} (c : ℂ) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) (hf : IsUnitaryGroupFinite f) :
    IsUnitaryGroupFinite (fun g => c * f g) := by
  unfold IsUnitaryGroupFinite at *
  have h1 : ∀ k ∈ Matrix.unitaryGroup (Fin N) ℂ, (fun g : Matrix (Fin N) (Fin N) ℂ => f (g * k)) ∈
      Submodule.span ℂ {f' : Matrix (Fin N) (Fin N) ℂ → ℂ |
        ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f' = fun g => f (g * k)} :=
    fun k hk => Submodule.subset_span ⟨k, hk, rfl⟩
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f' : Matrix (Fin N) (Fin N) ℂ → ℂ |
        ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f' = fun g => f (g * k)}) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e1 : (fun g : Matrix (Fin N) (Fin N) ℂ => (fun g => c * f g) (g * k)) = c • (fun g => f (g * k)) := by
    funext g; simp [smul_eq_mul]
  rw [SetLike.mem_coe, e1]
  exact Submodule.smul_mem _ c (h1 k hk)

theorem whittakerIntegral_smul {N : ℕ} (ψ : AddChar ℂ Circle) (c : ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    WPhiInf ψ (fun s => c * Φ s) = c * WPhiInf ψ Φ := by
  unfold WPhiInf
  rw [← integral_const_mul]
  congr 1 with b
  simp only
  ring

theorem decay_smul {N : ℕ} (κ : ℕ) (c : ℂ) (hc : c ≠ 0) (F : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hF : Decay κ F) : Decay κ (fun s => c * F s) := by
  unfold Decay at *
  intro j
  obtain ⟨C, hC⟩ := hF j
  let e : ℂ ≃L[ℝ] ℂ := ((LinearEquiv.smulOfNeZero ℂ ℂ c hc).restrictScalars ℝ).toContinuousLinearEquiv
  refine ⟨‖(e : ℂ →L[ℝ] ℂ)‖ * C, fun s hs => ?_⟩
  have h1 : (fun Y : Matrix (Fin N) (Fin N) ℂ => c * F ((1 + Y)⁻¹ * s * (1 + Y).map conj)) =
      e ∘ (fun Y => F ((1 + Y)⁻¹ * s * (1 + Y).map conj)) := by
    funext Y; simp [e, smul_eq_mul]
  beta_reduce
  rw [h1, e.iteratedFDeriv_comp_left]
  calc _ ≤ ‖(e : ℂ →L[ℝ] ℂ)‖ * ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ =>
          F ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _)


end ArtinGaloisProofs.ScalarMultipleStability
