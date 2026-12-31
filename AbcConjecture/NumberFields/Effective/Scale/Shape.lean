import AbcConjecture.NumberFields.Foundations.NumberFieldDefs
import AbcConjecture.NumberFields.LiouvilleRule.Model
import AbcConjecture.NumberFields.LiouvilleRule.WordsAndMirrors
import AbcConjecture.NumberFields.LiouvilleRule.FrameBasic
import AbcConjecture.Foundations.WittJets.LiouvillePoints.Frame
import AbcConjecture.Foundations.WittJets.LiouvillePoints.LimitStructure
import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.NumberFields.Calculus.RelativeDimensionLowerBound
import AbcConjecture.NumberFields.Calculus.GridVanishing
import AbcConjecture.NumberFields.Calculus.TemplateInequalities
import AbcConjecture.NumberFields.Calculus.StageInduction
import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees
import AbcConjecture.NumberFields.Calculus.PlaceFormPowers
import AbcConjecture.NumberFields.Calculus.TaylorExpansionModuloGrid
import AbcConjecture.NumberFields.Calculus.LastStageVanishing
import AbcConjecture.NumberFields.IntegralCoordinates.WittHensel
import AbcConjecture.NumberFields.FieldSide.Statements
import AbcConjecture.NumberFields.FieldSide.HouseCalculus
import AbcConjecture.NumberFields.FieldSide.FractionHeight
import AbcConjecture.NumberFields.FieldSide.ApproximateUnit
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

namespace AbcNumberFields.E.Scale
def machineF (a k : ℕ) : ℕ := preFree a (2 * k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * k ^ 4))
end AbcNumberFields.E.Scale

open scoped NNReal BigOperators
noncomputable section
