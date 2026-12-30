module
public import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField AbcNumberFields.UniformInequality

namespace RelationCoeff
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_mul_le₂ (x y : 𝓞 F) : lh (x * y) ≤ lh x + lh y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold lh
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem logHouse_neg (x : 𝓞 F) : lh (-x) = lh x := by
  unfold lh house
  push_cast
  rw [map_neg, norm_neg]

theorem logHouse_intCast (n : ℤ) : lh (n : 𝓞 F) = lp n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold lh lp
  rw [h, house_intCast, Int.cast_abs]

theorem logHouse_one₃ : lh (1 : 𝓞 F) = 0 := by
  have h := logHouse_intCast (F := F) 1
  push_cast at h
  rw [h]
  simp [lp]

theorem logHouse_zero₂ : lh (0 : 𝓞 F) = 0 := by
  have h := logHouse_intCast (F := F) 0
  push_cast at h
  rw [h]
  simp [lp]

theorem logHouse_pow_le₂ (x : 𝓞 F) (n : ℕ) : lh (x ^ n) ≤ n * lh x := by
  induction n with
  | zero => simp [logHouse_one₃]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [logHouse_mul_le₂ (x ^ n) x]

section Form
variable {R : Type} [CommRing R] {r : ℕ}

abbrev pointLetters (r : ℕ) : Fin 2 → Letter r := ![Letter.numer, Letter.denom]

theorem pointLetters_injective : Function.Injective (pointLetters r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

end Form

end RelationCoeff

end AbcNumberFields.BinaryForm
