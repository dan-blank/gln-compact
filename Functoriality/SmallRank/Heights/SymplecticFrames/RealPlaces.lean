import Functoriality.SmallRank.Heights.SymplecticFrames.Defs
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem rowHeight_HR_nonneg (R : Rows F n) : 0 ≤ RowsHeight R :=
  Finset.prod_nonneg fun _ _ => Real.iSup_nonneg fun _ => apply_nonneg _ _
theorem Red.mono {C C' : ℝ} {R : Rows F n} (h : Red C R) (hC : C ≤ C') : Red C' R := by
  have h1 := mul_le_mul_of_nonneg_right hC (rowHeight_HR_nonneg R)
  exact ⟨h.1.trans h1, fun w => ⟨fun i j => ((h.2 w).1 i j).trans h1, fun u =>
    ((h.2 w).2 u).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩⟩
end Fr
end AdelicSymplecticBasics
