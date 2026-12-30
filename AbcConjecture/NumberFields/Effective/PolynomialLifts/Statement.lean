import AbcConjecture.NumberFields.Effective.LiftsAtScale
import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

namespace AbcNumberFields.E.LiftsP

def liftOrder (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + mW 2000 n + 10
def heightOrder (n : ℕ) : ℕ := 530 + 224 * n
def scaleOrder (n : ℕ) : ℕ := 2 * (liftOrder n * heightOrder n) + 10 * (liftOrder n + 30)

end AbcNumberFields.E.LiftsP
