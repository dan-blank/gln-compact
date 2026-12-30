import AbcConjecture.NumberFields.Main
import AbcConjecture.NumberFields.Effective.Correspondence.Count
import AbcConjecture.NumberFields.Effective.Correspondence.Psi
import AbcConjecture.NumberFields.Effective.Correspondence.Situation
import AbcConjecture.NumberFields.Effective.Correspondence.Parameters
import AbcConjecture.NumberFields.Effective.Correspondence.Core
import AbcConjecture.NumberFields.Effective.Correspondence.ConstantsArithmetic
import AbcConjecture.NumberFields.Effective.Correspondence.NumericalBounds
import AbcConjecture.NumberFields.Effective.Homogenization.StatementFractionCalculus
import AbcConjecture.NumberFields.Effective.Scale.SlopeLawsFreeParameter
import AbcConjecture.NumberFields.Effective.Scale.Lemmas
import AbcConjecture.NumberFields.LiouvilleRule.Model

namespace AbcNumberFields.E.Scale
def machineF (a k : ℕ) : ℕ := preFree a (2 * k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * k ^ 4))
end AbcNumberFields.E.Scale

open scoped NNReal BigOperators
noncomputable section
