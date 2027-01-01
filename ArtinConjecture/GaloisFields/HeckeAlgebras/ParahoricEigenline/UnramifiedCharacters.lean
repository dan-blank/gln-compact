import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
variable {x : LocalCorrespondence.LF} {n : ℕ}

def valuationOrder (z : x.K) : ℤ := -WithZero.log (Valued.v z)

theorem order_mul_of_ne_zero₂ {y z : x.K} (hy : y ≠ 0) (hz : z ≠ 0) : valuationOrder (y * z) = valuationOrder y + valuationOrder z := by
  simp only [valuationOrder]
  rw [map_mul, WithZero.log_mul (by simpa using hy) (by simpa using hz)]
  ring

theorem ordv_eq_zero_of_valuation_eq_one {u : x.K} (h : Valued.v u = 1) : valuationOrder u = 0 := by
  rw [valuationOrder, h, WithZero.log_one, neg_zero]

def unr (α : ℂˣ) : x.K →*₀ ℂ where
  toFun z := if z = 0 then 0 else (α : ℂ) ^ valuationOrder z
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, ordv_eq_zero_of_valuation_eq_one (map_one _), zpow_zero]
  map_mul' y z := by
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : z = 0
    · simp [hz]
    rw [if_neg (mul_ne_zero hy hz), if_neg hy, if_neg hz, order_mul_of_ne_zero₂ hy hz, zpow_add₀ α.ne_zero]

def ram (χ : x.K →*₀ ℂ) (α : ℂˣ) : x.K →*₀ ℂ where
  toFun z := χ z * unr α z
  map_zero' := by simp
  map_one' := by simp
  map_mul' y z := by simp only [map_mul]; ring

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero x.v.ne_bot⟩
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem norm_one_iff {z : x.K} : ‖z‖ = 1 ↔ Valued.v z = 1 :=
  ⟨fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mp h.le) (Valued.toNormedField.one_le_norm_iff.mp h.ge),
    fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr h.le) (Valued.toNormedField.one_le_norm_iff.mpr h.ge)⟩

def ev (U : LocalCorrespondence.WD x 1) : x.W →* ℂ where
  toFun w := U.ρ w 0 0
  map_one' := by simp
  map_mul' a b := by simp [Matrix.mul_apply]

end ArtinGaloisProofs.f43
