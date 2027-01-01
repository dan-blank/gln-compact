import GaussianModel.MaassForms.AdicConstants.Defs

namespace Maass.Adic
open Matrix Module IsUltrametricDist

variable {E : Type} [NormedField E] {m n : Type} [Fintype m] [Fintype n] {Y Z : Submodule E (n → E)} {p q : Matrix n n E}

theorem exists_column (a : Matrix m n E) : ∃ x : n → E, (∀ v, ‖x v‖ ≤ 1) ∧ ∀ u v, ‖a u v‖ ≤ ‖a *ᵥ x‖ := by
  classical
  cases isEmpty_or_nonempty n; simp
  obtain ⟨w, h⟩ := Finite.exists_max fun v => ‖a.col v‖
  exact ⟨Pi.single w 1, fun v => by rw [Pi.single_apply]; split <;> simp, fun u v => (norm_le_pi_norm (a.col v) u).trans (by simpa using h v)⟩

variable [IsUltrametricDist E]

variable [DecidableEq n]

variable (E) in
def coords (s : Finset n) : Matrix n n E := diagonal fun u => if u ∈ s then 1 else 0

theorem exists_basis {Λ : Set (n → E)} (b : Bornology.IsBounded Λ) (o : ∀ u, ∃ c ≠ 0, Pi.single u c ∈ Λ) :
    ∃ (a : Matrix n n E) (e : n → n → E), (∀ u, e u ∈ Λ) ∧ (∀ x, ∑ u, (a *ᵥ x) u • e u = x) ∧ ∀ x ∈ Λ, ∀ u, ‖(a *ᵥ x) u‖ ≤ 2 := by
  obtain ⟨r, b⟩ := b.exists_norm_le
  let S := (fun e : Matrix n n E => ‖e.det‖) '' {e | ∀ u, e u ∈ Λ}
  have bdd : BddAbove S := ⟨_, Set.forall_mem_image.2 fun e m =>
    det_le (abv := NormedField.toAbsoluteValue E) fun u v => (norm_le_pi_norm (e u) v).trans (b _ (m u))⟩
  choose c ne o using o
  have mem : ‖(diagonal c).det‖ ∈ S := ⟨_, fun u => (congrArg (· ∈ Λ) (row_diagonal c u)).mpr (o u), rfl⟩
  have pos : 0 < sSup S := lt_csSup_of_lt bdd mem (norm_pos_iff.2 (by simp [Finset.prod_eq_zero_iff, ne]))
  obtain ⟨_, ⟨e, m, rfl⟩, l : _ < ‖e.det‖⟩ := exists_lt_of_lt_csSup ⟨_, mem⟩ (half_lt_self pos)
  have d : 0 < ‖e.det‖ := by linarith
  refine ⟨e.det⁻¹ • eᵀ.adjugate, e, m, fun x => ?_, fun x k u => ?_⟩ <;> rw [smul_mulVec, ← cramer_eq_adjugate_mulVec]
  · rw [← vecMul_eq_sum, ← mulVec_transpose, mulVec_smul, mulVec_cramer, det_transpose, inv_smul_smul₀ (norm_pos_iff.1 d)]
  have : ‖(e.updateRow u x).det‖ ≤ sSup S := le_csSup bdd ⟨_, fun v => by obtain rfl | n := eq_or_ne v u <;> simp [updateRow_ne, *, m _], rfl⟩
  rw [Pi.smul_apply, cramer_transpose_apply, norm_smul, norm_inv, inv_mul_le_iff₀ d]; linarith

end Maass.Adic
