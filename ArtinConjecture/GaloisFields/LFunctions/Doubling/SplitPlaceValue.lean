import ArtinConjecture.GaloisFields.LFunctions.Doubling.SchwartzTestFunction
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ZetaGammaFactorProduct
open LocalCorrespondence
variable {x : LF} {n : ℕ}

theorem dual_ex (V : WD x n) : ∃ U, V.IsDual U := by
  refine ⟨WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne V, 1, ?_, fun w => ?_⟩
  · rw [WeilDeligneDictionary.WeilDeligneDualParameter.dualWD_monodromy_eq_neg_transpose]; simp
  · rw [WeilDeligneDictionary.WeilDeligneDualParameter.dualWD_rho_eq_transpose_inv, Units.val_one, Matrix.mul_one, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel,
      map_one, Matrix.transpose_one]

end ArtinGaloisProofs.ZetaGammaFactorProduct
