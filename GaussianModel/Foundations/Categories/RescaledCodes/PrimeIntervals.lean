import GaussianModel.Foundations.CategoriesAndStructures.Ideals
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses

noncomputable section
namespace GaussianFoundations.Cat
open Filter Topology Function Bridge
variable {Z : Flow} (π : AnyPrimes Z) {P Q : Type}

structure Scattered (V : Q → ℕ → DivisorGroup P) : Prop where
  nonneg (q n) : 0 ≤ V q n
  le_one (q n) : dd (V q n) ≤ 1
  once {q n q' n' p} : 0 < (V q n).1 p → 0 < (V q' n').1 p → q = q' ∧ n = n'

end GaussianFoundations.Cat
