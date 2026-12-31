import ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s4l
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem map_stable (X : GL (Fin n) ℂ) (A B : LocalCorrespondence.Mat n) (hAB : B * X.val = X.val * A) (S : Submodule ℂ (Fin n → ℂ)) :
    (∀ a ∈ S, A.mulVecLin a ∈ S) ↔ ∀ b ∈ S.map X.val.mulVecLin, B.mulVecLin b ∈ S.map X.val.mulVecLin := by
  constructor
  · rintro h _ ⟨a, ha, rfl⟩
    refine ⟨A *ᵥ a, h a ha, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hAB]
  · intro h a ha
    obtain ⟨c, hc, e⟩ := h (X.val *ᵥ a) ⟨a, ha, rfl⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hAB] at e
    have : c = A *ᵥ a := by
      have := congrArg (fun z => (X⁻¹).val *ᵥ z) e
      simpa [mulVec_mulVec] using this
    simpa [this] using hc

theorem detOn_conj (X : GL (Fin n) ℂ) (A B : LocalCorrespondence.Mat n) (hAB : B * X.val = X.val * A) (S : Submodule ℂ (Fin n → ℂ)) :
    LocalCorrespondence.detOn B (S.map X.val.mulVecLin) = LocalCorrespondence.detOn A S := by
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · have hB := (map_stable X A B hAB S).1 hA
    rw [LocalCorrespondence.detOn, LocalCorrespondence.detOn, dif_pos hA, dif_pos hB]
    let eX : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinearMap X.val.mulVecLin (X⁻¹).val.mulVecLin
      (LinearMap.ext fun a => by simp [mulVec_mulVec]) (LinearMap.ext fun a => by simp [mulVec_mulVec])
    let e : S ≃ₗ[ℂ] S.map X.val.mulVecLin := eX.submoduleMap S
    have he : ∀ (a : Fin n → ℂ) (ha : a ∈ S), ((e ⟨a, ha⟩ : S.map X.val.mulVecLin) : Fin n → ℂ) = X.val *ᵥ a :=
      fun a ha => rfl
    have comm : (B.mulVecLin.restrict hB) ∘ₗ (e : S →ₗ[ℂ] S.map X.val.mulVecLin) =
        (e : S →ₗ[ℂ] S.map X.val.mulVecLin) ∘ₗ (A.mulVecLin.restrict hA) := by
      apply LinearMap.ext
      rintro ⟨a, ha⟩
      apply Subtype.ext
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_restrict_apply, he,
        mulVecLin_apply]
      rw [mulVec_mulVec, mulVec_mulVec, hAB]
    have key : B.mulVecLin.restrict hB =
        (e : S →ₗ[ℂ] S.map X.val.mulVecLin) ∘ₗ (A.mulVecLin.restrict hA) ∘ₗ (e.symm : S.map X.val.mulVecLin →ₗ[ℂ] S) := by
      apply LinearMap.ext
      intro b
      have h2 := LinearMap.congr_fun comm (e.symm b)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact h2
    rw [key]
    exact LinearMap.det_conj _ e
  · have hB : ¬ ∀ b ∈ S.map X.val.mulVecLin, B.mulVecLin b ∈ S.map X.val.mulVecLin := fun h => hA ((map_stable X A B hAB S).2 h)
    rw [LocalCorrespondence.detOn, LocalCorrespondence.detOn, dif_neg hA, dif_neg hB]

end ArtinGaloisProofs.e_s4l
