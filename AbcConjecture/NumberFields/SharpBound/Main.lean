import AbcConjecture.NumberFields.SharpBound.AbcInequality
import AbcConjecture.NumberFields.TripleExponential.Main

namespace AbcNumberFields.Sharp
open E
def templateSize (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
end AbcNumberFields.Sharp

noncomputable section
