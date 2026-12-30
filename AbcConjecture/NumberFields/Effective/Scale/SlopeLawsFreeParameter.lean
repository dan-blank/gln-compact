import AbcConjecture.NumberFields.Effective.Scale.Assembly
import AbcConjecture.NumberFields.Effective.FreeScale.KappaBounds
import AbcConjecture.NumberFields.Effective.FreeScale.Lifts
import AbcConjecture.NumberFields.Effective.FreeScale.CurveBound
import AbcConjecture.NumberFields.Effective.FreeScale.ZetaLaws
import AbcConjecture.NumberFields.Effective.FreeScale.LevelExistence
import AbcConjecture.NumberFields.Effective.ScaleStructure.CurveBound

noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations

def preFree (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * ExponentBound₂ 2000 n ^ 2)

end AbcNumberFields.E.Scale
