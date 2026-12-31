import Results.Clauses.GaloisRepresentations.IsobaricSums.Defs
import Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Statement
import ForMathlib.Modular.Galois.TorsionRepresentation

set_option autoImplicit false

noncomputable section

open Matrix Map UpperHalfPlane ModularForm Modular WeierstrassCurve
open scoped MatrixGroups Classical

namespace MainClauses.ArithmeticGeometry.Elliptic

def specialMat (s : ℤ) : SL(2, ℤ) := ⟨!![-s, -1; 1, 0], by simp [det_fin_two]⟩

theorem specialMat_denom (s : ℤ) (τ : ℍ) : denom (specialMat s) τ = τ := by
  rw [ModularGroup.denom_apply]
  simp [specialMat]

theorem specialMat_smul (s : ℤ) (τ : ℍ) (h : (τ : ℂ) ^ 2 + s * τ + 1 = 0) : specialMat s • τ = τ := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have e00 : specialMat s 0 0 = -s := rfl
  have e01 : specialMat s 0 1 = -1 := rfl
  have e10 : specialMat s 1 0 = 1 := rfl
  have e11 : specialMat s 1 1 = 0 := rfl
  rw [e00, e01, e10, e11, div_eq_iff (by simpa using τ.ne_zero)]
  simp only [eq_intCast]
  push_cast
  linear_combination -h

end MainClauses.ArithmeticGeometry.Elliptic
