import Mathlib

open Matrix Polynomial IsUltrametricDist

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds
section
variable {K ι : Type} [NormedField K] [IsUltrametricDist K] [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {M N : Matrix ι ι K} {S T : ℝ} {a b e : ι}

def sz (w : ι → ℝ) (M : Matrix ι ι K) (a b : ι) : ℝ := ‖M a b‖ * (w a / w b)
def Bd (w : ι → ℝ) (T : ℝ) (M : Matrix ι ι K) : Prop := ∀ a b, sz w M a b ≤ T

theorem det_le (u w : ι → ℝ) (h : ∀ a b, ‖M a b‖ ≤ u a * w b) : ‖M.det‖ ≤ ∏ a, u a * w a := by
  rw [det_apply']
  obtain ⟨σ, -, hσ⟩ := exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun σ : Equiv.Perm ι => ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i
  refine hσ.trans ?_
  rw [norm_mul, norm_prod, Finset.prod_mul_distrib, ← σ.prod_comp' Finset.univ (fun a _ => u a) (by simp), ← Finset.prod_mul_distrib]
  refine (mul_le_of_le_one_left (by positivity) (norm_intCast_le_one K _)).trans ?_
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _

variable (hw : ∀ a, 0 < w a)
include hw

theorem sz_nonneg : 0 ≤ sz w M a b := by have := hw a; have := hw b; unfold sz; positivity
theorem sz_le : sz w M a b ≤ T ↔ ‖M a b‖ ≤ T / w a * w b := by
  have := hw a; have := hw b
  rw [sz, ← le_div_iff₀ (by positivity)]; congr! 1; field_simp
theorem sz_term : ‖M a e * N e b‖ * (w a / w b) = sz w M a e * sz w N e b := by
  have := hw e; have := hw b
  rw [sz, sz, norm_mul]; field_simp
theorem sz_mul : ∃ e, sz w (M * N) a b ≤ sz w M a e * sz w N e b := by
  obtain ⟨e, -, h⟩ := exists_norm_finsetSum_le_of_nonempty ⟨a, Finset.mem_univ a⟩ fun e => M a e * N e b
  exact ⟨e, (mul_le_mul_of_nonneg_right h (div_pos (hw a) (hw b)).le).trans_eq (sz_term hw)⟩
theorem bd_one : Bd w 1 (1 : Matrix ι ι K) := fun a b => by
  rw [sz, one_apply]; split_ifs with h
  · simp [h, (hw b).ne']
  · simp
theorem bd_mul (hM : Bd w S M) (hN : Bd w T N) : Bd w (S * T) (M * N) := fun a b =>
  let ⟨e, h⟩ := sz_mul hw; h.trans (mul_le_mul (hM a e) (hN e b) (sz_nonneg hw) ((sz_nonneg hw).trans (hM a e)))
theorem bd_inv (hM : Bd w T M) (hT : 0 < T) (hd : ‖M.det‖ = T ^ Fintype.card ι) : Bd w T⁻¹ M⁻¹ := fun a b => by
  have := hw a; have := hw b
  have h := det_le (M := M.updateRow b (Pi.single a 1)) (fun c => T / w c * if c = b then w b / w a / T else 1) w fun c d => by
    have := hw d
    rw [updateRow_apply]; split_ifs with h
    · rw [Pi.single_apply, h]; split_ifs with h'
      · rw [h', norm_one]; exact le_of_eq (by field_simp)
      · rw [norm_zero]; positivity
    · rw [mul_one]; exact (sz_le hw).1 (hM c d)
  simp only [mul_right_comm _ _ (w _), div_mul_cancel₀ _ (hw _).ne', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_ite_eq'] at h
  rw [sz_le hw, inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv, norm_smul, norm_inv, hd, inv_mul_le_iff₀ (by positivity)]
  exact h.trans_eq (by field_simp)
end

variable {K : Type} [Field K] {n : ℕ}

end GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds
