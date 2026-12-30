import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModularFunctionField
import Mathlib.RingTheory.Algebraic.Basic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_ModularCurve_coeff_jqModC_neg_one

noncomputable section
open HahnSeries

namespace ModularCurve
p2m_export "ModularCurve" "jExpansionOverField jNum constantCoeff_jNum ofPowerSeries_coeff_of_neg jExpansion_pow"
p2m_open "ModularCurve"
namespace CharLRows

variable (K : Type*) [CommRing K]

theorem jExpansionOverField_pow (n : ℕ) :
    (jExpansionOverField K) ^ n = HahnSeries.single (-(n : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K ((jNum.map (Int.castRingHom K)) ^ n) := by
  have h : n • (-1 : ℤ) = -(n : ℤ) := by simp
  rw [jExpansionOverField, mul_pow, HahnSeries.single_pow, one_pow, h, ← map_pow]

theorem constantCoeff_jNum_map : PowerSeries.constantCoeff (jNum.map (Int.castRingHom K)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_jNum, map_one]

theorem coeff_jExpansionOverField_pow_self (n : ℕ) : ((jExpansionOverField K) ^ n).coeff (-(n : ℤ)) = 1 := by
  rw [jExpansionOverField_pow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, neg_add_cancel,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_jNum_map, one_pow]

theorem coeff_jExpansionOverField_neg_one : (jExpansionOverField K).coeff (-1 : ℤ) = 1 := by
  simpa using coeff_jExpansionOverField_pow_self K 1

end CharLRows

end ModularCurve
end

open _root_.ModularCurve _root_.FermatProofs.S_ModularCurve_coeff_jqModC_neg_one.ModularCurve in
theorem solution (K : Type*) [CommRing K] :
    (jExpansionOverField K).coeff (-1 : ℤ) = 1 :=
  CharLRows.coeff_jExpansionOverField_neg_one K
end S_ModularCurve_coeff_jqModC_neg_one
end FermatProofs
end
section

open ModularCurve
theorem ModularCurve.coeff_jExpansionOverField_neg_one (K : Type*) [CommRing K] :
    (jExpansionOverField K).coeff (-1 : ℤ) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_ModularCurve_coeff_jqModC_neg_one.solution
end
