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
import AbcConjecture.NumberFields.Effective.Scale.Assembly
import AbcConjecture.NumberFields.Effective.FreeScale.KappaBounds
import AbcConjecture.NumberFields.Effective.FreeScale.Lifts
import AbcConjecture.NumberFields.Effective.FreeScale.CurveBound
import AbcConjecture.NumberFields.Effective.FreeScale.ZetaLaws
import AbcConjecture.NumberFields.Effective.FreeScale.LevelExistence
import AbcConjecture.NumberFields.Effective.ScaleStructure.CurveBound
import AbcConjecture.NumberFields.Effective.Scale.Lemmas
import AbcConjecture.NumberFields.Effective.Certificate.Defs
import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds
import AbcConjecture.NumberFields.FieldSide.Statements

namespace AbcNumberFields.Tower
open E UniformInequality

def homogBound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

end AbcNumberFields.Tower
