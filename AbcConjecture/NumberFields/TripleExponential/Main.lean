import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.Statement.Explicit
import AbcConjecture.NumberFields.TowerBound.Bounds
import AbcConjecture.NumberFields.Effective.PolynomialLifts.Statement
import AbcConjecture.NumberFields.Elimination.Bounds

namespace AbcNumberFields.Three
open E UniformInequality Elimination
def lengthBound (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * LiftsP.scaleOrder n)
def templateSize (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
end AbcNumberFields.Three

noncomputable section
