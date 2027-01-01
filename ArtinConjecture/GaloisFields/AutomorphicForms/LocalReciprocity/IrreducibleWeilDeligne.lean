import ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.SatakeParameters
set_option autoImplicit false
open scoped Classical
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity
open LocalCorrespondence (lf)

section wd
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem iso_refl (V : LocalCorrespondence.WD x m) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem iso_symm {V U : LocalCorrespondence.WD x m} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · calc V.N * (X⁻¹ : GL (Fin m) ℂ).val = (X⁻¹ : GL (Fin m) ℂ).val * (X.val * V.N) * (X⁻¹ : GL (Fin m) ℂ).val := by
          rw [← mul_assoc (X⁻¹ : GL (Fin m) ℂ).val, Units.inv_mul, one_mul]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * (U.N * X.val) * (X⁻¹ : GL (Fin m) ℂ).val := by rw [hN]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * U.N := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  · calc V.ρ w * (X⁻¹ : GL (Fin m) ℂ).val = (X⁻¹ : GL (Fin m) ℂ).val * (X.val * V.ρ w) * (X⁻¹ : GL (Fin m) ℂ).val := by
          rw [← mul_assoc (X⁻¹ : GL (Fin m) ℂ).val, Units.inv_mul, one_mul]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * (U.ρ w * X.val) * (X⁻¹ : GL (Fin m) ℂ).val := by rw [hρ w]
      _ = (X⁻¹ : GL (Fin m) ℂ).val * U.ρ w := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]

theorem irr_of_iso {V U : LocalCorrespondence.WD x m} (h : V.Iso U) (hU : U.Irr) : V.Irr := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨hU.1, fun S hS => ?_⟩
  have hinj : Function.Injective X.val.mulVecLin := fun a b e => by
    have := congrArg (fun c => (X⁻¹ : GL (Fin m) ℂ).val *ᵥ c) e
    simpa [Matrix.mulVec_mulVec] using this
  have hS' : ∀ w, ∀ a ∈ S.map X.val.mulVecLin, U.ρ w *ᵥ a ∈ S.map X.val.mulVecLin := by
    rintro w _ ⟨b, hb, rfl⟩
    refine ⟨V.ρ w *ᵥ b, hS w b hb, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hρ w]
  rcases hU.2 _ hS' with h0 | h1
  · left
    rw [← Submodule.comap_map_eq_of_injective hinj S, h0, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hinj]
  · right
    rw [← Submodule.comap_map_eq_of_injective hinj S, h1, Submodule.comap_top]

end wd

end ArtinGaloisProofs.SatakeLocalReciprocity
