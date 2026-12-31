import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.RealIwasawa
import Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
section
open MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
open AdelicSymplecticBasics
variable {n : ℕ}
theorem K_bdd (n : ℕ) : ∃ c, 0 ≤ c ∧ ∀ k ∈ Kre n, matrixEntrySupNorm k.val ≤ c := by
  have hc : Continuous fun k : Sp n ℝ => matrixEntrySupNorm k.val :=
    mnorm_cont.comp (continuous_subtype_val (p := fun g => g ∈ Sp n ℝ))
  obtain ⟨c, h⟩ := (Kre_compact (n := n)).bddAbove_image hc.continuousOn
  exact ⟨max c 0, le_max_right _ _, fun k hk => (h ⟨k, hk, rfl⟩).trans (le_max_left _ _)⟩
end SymplecticTransfer.HeightCountXiIntegral
end
end
section
open MeasureTheory Filter Topology Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightCountXiIntegral
open AdelicSymplecticBasics
variable {n : ℕ}
theorem diag_ne {R : Type} [Field R] {t : GL (Fin n) R} (ht : IsDiag' t) (i) : t.val i i ≠ 0 := fun h => by
  have := congrFun (congrFun t.mul_inv i) i
  rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => by rw [ht i j hj.symm, zero_mul]) (by simp), h] at this
  simp at this
theorem diag_eq {R : Type} [Field R] {t : GL (Fin n) R} (ht : IsDiag' t) :
    t = dg fun i => Units.mk0 (t.val i i) (diag_ne ht i) := by
  ext i j; by_cases h : i = j
  · simp [diagonalGL_val, h]
  · simp [diagonalGL_val, h, ht i j h]
theorem exists_iwasawa_of_isDiag {t : GL (Fin n) ℝ} (ht : IsDiag' t) : ∃ T, ∃ ε ∈ Kre n, mS t = dgR T * ε ∧
    ∀ i, |t.val i i| = Real.exp (T i) := by
  have h0 := diag_ne ht
  have e : ∀ i, Real.exp (Real.log |t.val i i|) = |t.val i i| := fun i => Real.exp_log (abs_pos.2 (h0 i))
  refine ⟨fun i => Real.log |t.val i i|, mS (dg fun i => Units.mk0 (t.val i i / |t.val i i|)
    (div_ne_zero (h0 i) (abs_ne_zero.2 (h0 i)))), ?_, ?_, fun i => (e i).symm⟩
  · rw [mem_Kre, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
    have : ∀ i, |t.val i i| * |t.val i i| = t.val i i * t.val i i := fun i => abs_mul_abs_self _
    simp only [diagonal_transpose, diagonal_mul_diagonal, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, ← diagonal_one]
    congr 2 <;> ext i <;> simp [div_mul_div_comm, this, h0]
  · rw [dgR, ← siegelLevi_mul, ← diagonalGL_mul₂]; congr 1
    refine (diag_eq ht).trans ?_
    congr 1; ext i
    have := abs_ne_zero.2 (h0 i)
    simp only [Units.val_mk0, Pi.mul_apply, Units.val_mul, e]; field_simp
theorem iwasawa_decomposition_sp_real (g : Sp n ℝ) : ∃ x : unipotentRadicalSp (wtB n) ℝ, ∃ T, ∃ k ∈ Kre n, g = x.1 * (dgR T * k) := by
  obtain ⟨ν, t, k, h1, h2, h3, h4⟩ := iwasawa_real g.2
  obtain ⟨x, hx, e⟩ := borel_of_rows g.2 h3.1 ν t h1 h4
  obtain ⟨y, hy, rfl⟩ := inMaximalUnipotent_iff_exists_mem_borelRadical.1 hx
  obtain ⟨T, ε, hε, e', -⟩ := exists_iwasawa_of_isDiag h2
  refine ⟨⟨y, hy⟩, T, ε * ⟨k, h3.1⟩, mul_mem hε (inRealMaxCompactSp_iff.1 h3), ?_⟩
  rw [← mul_assoc (dgR T), ← e', ← mul_assoc]; exact Subtype.ext e
variable {σ : URep (Sp n ℝ)} {κ κ' : ℝ} {ν : Measure (unipotentRadicalSp (wtB n) ℝ)} [ν.IsHaarMeasure]
  [ν.IsMulRightInvariant] {χ : unipotentRadicalSp (wtB n) ℝ → ℂ} {u u' : σ.E}
end SymplecticTransfer.HeightCountXiIntegral
end
end
