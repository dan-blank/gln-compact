import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import ForMathlib.NumberTheory.HeckeCharacters.Defs

open scoped NumberField
open NumberField Complex

namespace Science.HeckeCharacters

variable {K : Type*} [Field K]

theorem IsTotallyPositive.mul {x y : K} (hx : IsTotallyPositive x) (hy : IsTotallyPositive y) :
    IsTotallyPositive (x * y) := fun σ => by
  rw [map_mul]; exact mul_pos (hx σ) (hy σ)

variable [NumberField K]

end Science.HeckeCharacters
