import ForMathlib.LinearAlgebra.SmallEntries.Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι]

namespace GeneralLinearGroup

instance countable {n : ℕ} : Countable (GL (Fin n) ℤ) :=
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  Units.val_injective.countable

end GeneralLinearGroup

end Matrix
