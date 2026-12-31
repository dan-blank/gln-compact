import AnabelianGeometry.ReciprocityLaw.DeRham.HomologySum
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Kummer
import AnabelianGeometry.ReciprocityLaw.GoodReduction.WeilFunctionalEquation


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

theorem homologyIsSum (fourteen : AbelianCuspForms.GaloisFormAllNumberFields) (faltings : ProPGrothendieck.FW.F1)
    (classGroup : Reduction.ClassGroupGlobal) (weil : ClassGroupWeil) : HomologyIsSum :=
  homologyIsSum_of fourteen faltings Reduction.kummer Reduction.weilReciprocal classGroup weil

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
