import AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCellBlocks

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellParametrisation
open GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def LastColumnMatrix₂ (x : Fin m → 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := of fun a b => if b = Fin.last m then Fin.lastCases (motive := fun _ => 𝕜) 0 x a else 0

lemma Cw_mul_Cw_eq_zero (x y : Fin m → 𝕜) : LastColumnMatrix₂ x * LastColumnMatrix₂ y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = Fin.last m
  · subst hc; simp [LastColumnMatrix₂]
  · simp [LastColumnMatrix₂, hc]

lemma columnUnipotent_val_eq_one_add_lastColumnMatrix (x : Fin m → 𝕜) : (uc x).val = 1 + LastColumnMatrix₂ x := by
  have hM : (of fun a b : Fin (m + 1) => (if a = b then (1 : 𝕜) else 0) + if b = Fin.last m then Fin.lastCases (motive := fun _ => 𝕜) 0 x a else 0) = 1 + LastColumnMatrix₂ x := by
    ext a b; simp [LastColumnMatrix₂, Matrix.one_apply]
  have hu : IsUnit (of fun a b : Fin (m + 1) => (if a = b then (1 : 𝕜) else 0) + if b = Fin.last m then Fin.lastCases (motive := fun _ => 𝕜) 0 x a else 0) := by
    rw [hM]
    refine ⟨⟨1 + LastColumnMatrix₂ x, 1 - LastColumnMatrix₂ x, ?_, ?_⟩, rfl⟩
    · rw [add_mul, mul_sub, mul_sub, Cw_mul_Cw_eq_zero]; simp
    · rw [sub_mul, mul_add, mul_add, Cw_mul_Cw_eq_zero]; simp
  unfold uc gm
  rw [dif_pos hu]
  exact hM

lemma mul_uc1 (N : GL (Fin (m + 1)) 𝕜) (x : Fin m → 𝕜) (a : Fin (m + 1)) (b : Fin m) : (N * uc x).val a b.castSucc = N.val a b.castSucc := by
  rw [Units.val_mul, columnUnipotent_val_eq_one_add_lastColumnMatrix, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  have : b.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last b).ne
  simp [LastColumnMatrix₂, this]

lemma mul_columnUnipotent_apply_last (N : GL (Fin (m + 1)) 𝕜) (x : Fin m → 𝕜) (a : Fin (m + 1)) : (N * uc x).val a (Fin.last m) = N.val a (Fin.last m) + ∑ c : Fin m, N.val a c.castSucc * x c := by
  rw [Units.val_mul, columnUnipotent_val_eq_one_add_lastColumnMatrix, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [LastColumnMatrix₂]

lemma mul_permMatrix_inv_apply₃ {k : ℕ} (π : Equiv.Perm (Fin k)) (g : GL (Fin k) 𝕜) (a b : Fin k) : (g * (pm π)⁻¹).val a b = g.val a (π b) := by
  have : ((pm π : GL (Fin k) 𝕜)⁻¹).val = (1 : Matrix _ _ 𝕜).submatrix (Equiv.refl _) π := rfl
  rw [Units.val_mul, this, Matrix.mul_apply]
  simp [Matrix.one_apply]

lemma coords (a : 𝕜ˣ) (h : GL (Fin m) 𝕜) (x : Fin m → 𝕜) (q : GL (Fin (m + 1)) 𝕜) (h1 : ∀ i j, q.val i.succ j.succ = h.val i j) (h2 : ∀ i : Fin m, q.val i.succ 0 = 0)
    (h3 : q.val 0 0 = a.val) : LowerLeftBlock₅ (q * (sg (m + 1))⁻¹ * uc x).val = h.val ∧ xk (q * (sg (m + 1))⁻¹ * uc x).val = x ∧ ak (q * (sg (m + 1))⁻¹ * uc x).val = a.val := by
  have s1 : ∀ (i : Fin (m + 1)) (b : Fin m), (q * (sg (m + 1))⁻¹).val i b.castSucc = q.val i b.succ := by
    intro i b; unfold sg; rw [mul_permMatrix_inv_apply₃, finRotate_succ_apply, Fin.coeSucc_eq_succ]
  have s2 : ∀ i : Fin (m + 1), (q * (sg (m + 1))⁻¹).val i (Fin.last m) = q.val i 0 := by
    intro i; unfold sg; rw [mul_permMatrix_inv_apply₃, finRotate_succ_apply, Fin.last_add_one]
  have hB : LowerLeftBlock₅ (q * (sg (m + 1))⁻¹ * uc x).val = h.val := by
    ext i j
    show (q * (sg (m + 1))⁻¹ * uc x).val i.succ j.castSucc = _
    rw [mul_uc1, s1, h1]
  have hc : ck (q * (sg (m + 1))⁻¹ * uc x).val = h.val.mulVec x := by
    funext i
    show (q * (sg (m + 1))⁻¹ * uc x).val i.succ (Fin.last m) = _
    rw [mul_columnUnipotent_apply_last, s2, h2, zero_add, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun c _ => by rw [s1, h1]
  have hx : xk (q * (sg (m + 1))⁻¹ * uc x).val = x := by
    unfold xk
    rw [hB, hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_val_ne_zero₂ h)), Matrix.one_mulVec]
  refine ⟨hB, hx, ?_⟩
  unfold ak
  rw [hx, mul_columnUnipotent_apply_last, s2, h3]
  simp only [mul_uc1]
  ring

lemma det_uni {k : ℕ} (y : GL (Fin k) 𝕜) (hy : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [hy i i le_rfl, if_pos rfl]
  · intro i j hij
    have hij' : j < i := hij
    rw [hy i j hij'.le, if_neg (ne_of_gt hij')]

lemma det_diagonalUnits {k : ℕ} (t : Fin k → 𝕜ˣ) : (dg t).val.det = ∏ i, (t i).val := by
  show (diagonal fun i => (t i).val).det = _
  rw [Matrix.det_diagonal]

end GeneralLinearForms.Proofs₂.CellParametrisation
