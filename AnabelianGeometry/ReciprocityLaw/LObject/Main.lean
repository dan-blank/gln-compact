import AnabelianGeometry.ReciprocityLaw.LObject.Artin
import AnabelianGeometry.ReciprocityLaw.LObject.CuspCharacter
import AnabelianGeometry.ReciprocityLaw.LObject.CuspSequence
import AnabelianGeometry.ReciprocityLaw.LObject.Composition
import AnabelianGeometry.ReciprocityLaw.LObject.Places
import AnabelianGeometry.ReciprocityLaw.LObject.Resolution
import AnabelianGeometry.ReciprocityLaw.LObject.ZetaProduct
import AnabelianGeometry.ReciprocityLaw.LObject.ShapiroDeterminants
import AnabelianGeometry.ReciprocityLaw.LObject.SecondHomologyCharacter
import AnabelianGeometry.ReciprocityLaw.LObject.SecondHomologyCyclotomic
import AnabelianGeometry.ReciprocityLaw.LObject.Transfer
import AnabelianGeometry.ReciprocityLaw.LObject.Values
import AnabelianGeometry.ReciprocityLaw.Schemes.Main


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem LObject.lObjectTheorem_of_branchCycle (riemann : TypeOfModel)
    (branchCycle : CuspCyclotomic) : LObjectTheorem :=
  lObjectTheorem_of transferUnique transferOfProduct foxResolution (valueOnCocycles foxResolution)
    shapiro cuspSequence frobeniusCycles topCharacter cuspCharacter
    (fun K _ _ X h => (curveOverIffModel K K X).1 ((curveIffCurveOver K X).1 h))
    (topCyclotomic riemann cuspCharacter branchCycle) branchCycle

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
