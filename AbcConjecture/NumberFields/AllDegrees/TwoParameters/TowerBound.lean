import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Main
import AbcConjecture.NumberFields.TripleExponential.TowerBound
import AbcConjecture.NumberFields.OneSidedEstimates.LinearScale

namespace AbcNumberFields.DegreeFree.Two
open E E.TowerBound UniformInequality BinaryForm BinaryForm.Cert NumberField
open AbcVojtaHyperbolicity (tower)

open Three (below_lift below_of_le_two_pow)
open Tower (below_pow_of_le_two_pow)

theorem slopeExp_le {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : slopeExp n ≤ 2 ^ (3 * x + 56) :=
  calc slopeExp n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((OneSided.linearOrder_mul_le h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

end AbcNumberFields.DegreeFree.Two
