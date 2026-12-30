import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModularFunctionField
import Mathlib.RingTheory.Algebraic.Basic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_ModularCurve_coeff_jqModC_pow_of_lt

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

theorem coeff_jExpansionOverField_pow_of_lt {n : ℕ} {m : ℤ} (hm : m < -(n : ℤ)) : ((jExpansionOverField K) ^ n).coeff m = 0 := by
  rw [jExpansionOverField_pow, HahnSeries.coeff_single_mul, one_mul]
  exact ofPowerSeries_coeff_of_neg _ (by omega)

end CharLRows

end ModularCurve
end

open _root_.ModularCurve _root_.FermatProofs.S_ModularCurve_coeff_jqModC_pow_of_lt.ModularCurve in
theorem solution (K : Type*) [CommRing K] {b : ℕ} {m : ℤ} (hm : m < -(b : ℤ)) :
    ((jExpansionOverField K) ^ b).coeff m = 0 :=
  CharLRows.coeff_jExpansionOverField_pow_of_lt K hm
end S_ModularCurve_coeff_jqModC_pow_of_lt
end FermatProofs
end
section

open ModularCurve
theorem ModularCurve.coeff_jExpansionOverField_pow_of_lt (K : Type*) [CommRing K] {b : ℕ} {m : ℤ} (hm : m < -(b : ℤ)) :
    ((jExpansionOverField K) ^ b).coeff m = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_ModularCurve_coeff_jqModC_pow_of_lt.solution
end
