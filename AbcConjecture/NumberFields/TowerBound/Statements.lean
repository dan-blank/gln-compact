import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.Statement.Explicit
import AbcConjecture.NumberFields.TowerBound.Bounds

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.Tower
open E AbcFoundations AbcFoundations.Heights MvPolynomial UniformInequality
open AbcFoundations.WittJets (LatticeWord Scale)

def TowerBound : Prop :=
  ∀ d t : ℕ, fieldConstant d t < AbcVojtaHyperbolicity.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

end AbcNumberFields.Tower
