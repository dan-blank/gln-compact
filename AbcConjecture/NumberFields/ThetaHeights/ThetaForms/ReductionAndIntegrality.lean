module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem modularJacobian_apply (F : BaseIndex g → BaseRing g) (x : baseOpen g) :
    (modularJacobian F).1 x = ((2 * Real.pi * I) ^ Fintype.card (SiegelIndex g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (smoothRing.jacobian F).1 x) := rfl

theorem ThetaSymmetry.modularJacobian_pullback {M : ℕ} (Γ : ThetaSymmetry g M) (F : BaseIndex g → BaseRing g) :
    modularJacobian (fun s => Γ.pullback (F s)) =
      levelRoot M ^ Γ.volumeExponent • Γ.pullback (modularJacobian F) := by
  apply Subtype.ext
  funext x
  have hj : (smoothRing.jacobian fun s => Γ.pullback (F s)).1 x =
      (smoothRing.jacobian F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) :=
    smoothRing.jacobian_pullback Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (modularJacobian fun s => Γ.pullback (F s)).1 x =
    levelRoot M ^ Γ.volumeExponent * (modularJacobian F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [modularJacobian_apply, modularJacobian_apply, hj, Γ.det_fderiv x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem ThetaSymmetry.thetaNull_eq {M : ℕ} (Γ : ThetaSymmetry g M) (a : Characteristic g M) :
    thetaNull M a = levelRoot M ^ Γ.exponent a • Γ.pullback (thetaNull M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel (baseMatrix x.1) := x.2
  change (thetaNull M a).1 x = levelRoot M ^ Γ.exponent a * (thetaNull M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [thetaNull_apply, thetaNull_apply]
  change _ = _ * (Γ.map x.1 none * thetaConstant M (baseMatrix (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.baseMatrix_map x, Γ.thetaConstant_eq _ hx a]
  ring

theorem ThetaSymmetry.gradientForm_eq {M : ℕ} (Γ : ThetaSymmetry g M) (E : Fin g → Characteristic g M) :
    gradientForm M E =
      levelRoot M ^ (Γ.gradientExponent + ∑ i, Γ.exponent (E i)) • Γ.pullback (gradientForm M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel (baseMatrix x.1) := x.2
  change (gradientForm M E).1 x = levelRoot M ^ (Γ.gradientExponent + ∑ i, Γ.exponent (E i)) *
    (gradientForm M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [gradientForm_apply, gradientForm_apply]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * gradientDeterminant M (baseMatrix (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.baseMatrix_map x, Γ.gradientDeterminant_eq _ hx E]
  ring

theorem thetaNull_mem_modularRing (M : ℕ) (c : Characteristic g M) : thetaNull M c ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem gradientForm_mem_modularRing (M : ℕ) (E : Fin g → Characteristic g M) :
    gradientForm M E ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem levelRoot_mem_modularRing (M : ℕ) : algebraMap ℂ (BaseRing g) (levelRoot M) ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem modularJacobian_mem_modularRing {M : ℕ} {F : BaseRing g} (hF : F ∈ modularRing g M) (f : Frame g M)
    (i : BaseIndex g) : modularJacobian (Function.update (fun s => thetaNull M (f s)) i F) ∈ modularRing g M := by
  rw [modularRing, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem frameForm_mem_modularRing (M : ℕ) (f : Frame g M) : frameForm M f ∈ modularRing g M := by
  have h := modularJacobian_mem_modularRing (thetaNull_mem_modularRing M (f none)) f none
  rwa [Function.update_eq_self] at h

end AbcNumberFields.ThetaHeights
