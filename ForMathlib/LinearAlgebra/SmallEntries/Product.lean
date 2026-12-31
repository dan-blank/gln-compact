import ForMathlib.LinearAlgebra.SmallEntries.EntryBound
import ForMathlib.LinearAlgebra.Determinant.Cramer
import ForMathlib.Analysis.SumBounds
import ForMathlib.LinearAlgebra.PositiveForm.Basic
import ForMathlib.LinearAlgebra.Integral.IntegerMatrix
import ForMathlib.Elimination.DegreeHeightBounds

namespace Matrix

variable {ι : Type*} [Fintype ι]

namespace GeneralLinearGroup

instance countable {n : ℕ} : Countable (GL (Fin n) ℤ) :=
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  Units.val_injective.countable

end GeneralLinearGroup

end Matrix
