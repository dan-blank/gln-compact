import ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.a12
open LocalCorrespondence

variable {x : LocalCorrespondence.LF}

theorem isSum_iso {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {n : ℕ} {U U' : WD x n}
    (h : WD.IsSum V s U) (hi : U.Iso U') : WD.IsSum V s U' := by
  obtain ⟨hn, j, hj, hjj⟩ := h
  obtain ⟨X, hXN, hXρ⟩ := hi
  refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have : ∀ i, LinearMap.range (X.val * j i).mulVecLin =
        (LinearMap.range (j i).mulVecLin).map X.val.mulVecLin := by
      intro i
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    simp_rw [this, ← Submodule.map_iSup, hj, Submodule.map_top]
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(X⁻¹ : GL (Fin n) ℂ).val *ᵥ y, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · rw [← Matrix.mul_assoc, hXN, Matrix.mul_assoc, (hjj i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hXρ w, Matrix.mul_assoc, (hjj i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

theorem smallF_iso {n : ℕ} {U U' : WD x n} (h : ArtinGalois.Par.SmallF U) (hi : U.Iso U') : ArtinGalois.Par.SmallF U' := by
  obtain ⟨k, d, V, t, h1, h2, h3⟩ := h
  exact ⟨k, d, V, t, h1, isSum_iso h2 hi, isSum_iso h3 hi⟩

theorem iso_symm {n : ℕ} {U U' : WD x n} (hi : U.Iso U') : U'.Iso U := by
  obtain ⟨X, hXN, hXρ⟩ := hi
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) hXN
    simp only [Matrix.mul_assoc] at this
    simpa [← Matrix.mul_assoc, Units.inv_mul, Units.mul_inv] using this.symm
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) (hXρ w)
    simp only [Matrix.mul_assoc] at this
    simpa [← Matrix.mul_assoc, Units.inv_mul, Units.mul_inv] using this.symm

theorem conj_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (X : GL (Fin n) ℂ) (h : B * X.val = X.val * A) :
    B = X.val * A * (X⁻¹ : GL (Fin n) ℂ).val := by
  rw [← h, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem conj_eq' {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (X : GL (Fin n) ℂ) (h : B * X.val = X.val * A) :
    A * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * B := by
  rw [conj_eq X h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

theorem mult_iso {n : ℕ} {U U' : WD x n} (hi : U.Iso U') (μ : x.W →* ℂˣ) :
    ArtinGalois.Par.mult U' μ = ArtinGalois.Par.mult U μ := by
  obtain ⟨X, -, hXρ⟩ := hi
  unfold ArtinGalois.Par.mult
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear X.val.mulVecLin (X⁻¹ : GL (Fin n) ℂ).val.mulVecLin
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
  have key : (⨅ w, LinearMap.ker (U'.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ)) =
      (⨅ w, LinearMap.ker (U.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ)).map
        (e : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
    ext v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map,
      Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
    constructor
    · intro hv
      refine ⟨(X⁻¹ : GL (Fin n) ℂ).val *ᵥ v, fun w => ?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, conj_eq' X (hXρ w), ← Matrix.mulVec_mulVec, hv w, Matrix.mulVec_smul]
      · simp [e, Matrix.mulVec_mulVec]
    · rintro ⟨v0, hv0, rfl⟩ w
      change U'.ρ w *ᵥ (X.val *ᵥ v0) = (μ w : ℂ) • (X.val *ᵥ v0)
      rw [Matrix.mulVec_mulVec, hXρ w, ← Matrix.mulVec_mulVec, hv0 w, Matrix.mulVec_smul]
  rw [key, LinearEquiv.finrank_map_eq]

end ArtinGaloisProofs.a12
