import Mathlib
import ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.UnitriangularFlag
noncomputable section
namespace ArtinAllFieldsProofs.TameResiduallyTrivialRestriction
open Matrix

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] {N : ℕ}

theorem exists_unitri (P : Subgroup (GL (Fin N) k)) (hP : IsPGroup p P) :
    ∃ Y : GL (Fin N) k, ∀ A ∈ P, ∀ i j, j ≤ i →
      (((Y⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) * (A : Matrix (Fin N) (Fin N) k) * (Y : Matrix (Fin N) (Fin N) k)) i j =
        if i = j then 1 else 0 := by
  classical
  obtain ⟨v, hli, hv⟩ := ArtinAllFieldsProofs.CrystallinePath.PGroupStableFlag.flag_aux P hP N le_rfl
  let Ym : Matrix (Fin N) (Fin N) k := Matrix.of fun i j => v j i
  have hYu : IsUnit Ym := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hli using 1
    funext j i
    rfl
  refine ⟨hYu.unit, fun A hA i j hji => ?_⟩
  set M := ((hYu.unit⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) * A * (hYu.unit : Matrix (Fin N) (Fin N) k) with hMdef
  have hYM : Ym * M = (A : Matrix (Fin N) (Fin N) k) * Ym := by
    have e : (hYu.unit : Matrix (Fin N) (Fin N) k) = Ym := rfl
    have h2 : (hYu.unit : Matrix (Fin N) (Fin N) k) * M = (A : Matrix (Fin N) (Fin N) k) * hYu.unit := by
      rw [hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rwa [e] at h2
  obtain ⟨l, hl, hlv⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 (hv A hA j)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hlv
  have hcol : ∑ i', M i' j • v i' = (A : Matrix (Fin N) (Fin N) k).mulVec (v j) := by
    ext i''
    have := congrFun (congrFun hYM i'') j
    simp only [Matrix.mul_apply, Ym, Matrix.of_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hzero := Fintype.linearIndependent_iff.1 hli (fun i' => M i' j - ((if i' = j then 1 else 0) + l i')) (by
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcol, hlv, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel) i
  have hli0 : l i = 0 := by
    by_contra h
    have := hl (Finsupp.mem_support_iff.2 h)
    exact absurd (show i < j from this) (not_lt.2 hji)
  rw [hli0, add_zero] at hzero
  exact sub_eq_zero.1 hzero

end ArtinAllFieldsProofs.TameResiduallyTrivialRestriction
