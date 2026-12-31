import AnabelianGeometry.ReciprocityLaw.LObject.CuspCyclotomic
import AnabelianGeometry.ReciprocityLaw.LObject.Main


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem lObjectTheorem_holds : LObjectTheorem :=
  LObject.lObjectTheorem_of_branchCycle typeOfModel LObject.cuspCyclotomic

theorem lObjectArtinValues : LObjectArtinValues := LObject.lObjectArtinValues

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
