import ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.LocalFactorsIndependent
import ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedShift
variable {x : LF} {n : ℕ}

theorem dual_unique {V U U' : WD x n} (h : V.IsDual U) (h' : V.IsDual U') : U.Iso U' := by
  obtain ⟨B, bN, bρ⟩ := h
  obtain ⟨B', bN', bρ'⟩ := h'
  have k : ∀ (C : GL (Fin n) ℂ) (A : WD x n), (∀ w, (V.ρ w)ᵀ * C.val * A.ρ w = C.val) →
      ∀ w, C.val * A.ρ w = (V.ρ w⁻¹)ᵀ * C.val := fun C A hA w => by
    conv_rhs => rw [← hA w]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one, one_mul]
  refine ⟨B'⁻¹ * B, ?_, fun w => ?_⟩
  · refine B'.isUnit.mul_left_cancel ?_
    have e : B'.val * U'.N = -(V.Nᵀ * B'.val) := by rw [bN', neg_neg]
    rw [Units.val_mul, ← mul_assoc B'.val U'.N, e, neg_mul, mul_assoc V.Nᵀ, Units.mul_inv_cancel_left, bN, neg_neg,
      mul_assoc B'⁻¹.val, Units.mul_inv_cancel_left]
  · refine B'.isUnit.mul_left_cancel ?_
    rw [Units.val_mul, ← mul_assoc, k B' U' bρ' w, mul_assoc, Units.mul_inv_cancel_left, ← k B U bρ w,
      mul_assoc, Units.mul_inv_cancel_left]

theorem dual_iso {V V' U : WD x n} (hi : V'.Iso V) (h : V.IsDual U) : V'.IsDual U := by
  obtain ⟨X, xN, xρ⟩ := hi
  obtain ⟨B, bN, bρ⟩ := h
  let XT : GL (Fin n) ℂ := ⟨X.valᵀ, (X⁻¹).valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
  refine ⟨XT * B, ?_, fun w => ?_⟩
  · show V'.Nᵀ * (X.valᵀ * B.val) = -(X.valᵀ * B.val * U.N)
    rw [← mul_assoc, ← transpose_mul, ← xN, transpose_mul, mul_assoc, bN, mul_neg, mul_assoc]
  · show (V'.ρ w)ᵀ * (X.valᵀ * B.val) * U.ρ w = X.valᵀ * B.val
    rw [← mul_assoc, ← transpose_mul, ← xρ, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc _ B.val, bρ]

end ArtinGaloisProofs.WeilDeligneUnramifiedShift
