import AnabelianGeometry.ReciprocityLaw.LFunctions.HasseWeilUnconditional
import AnabelianGeometry.ReciprocityLaw.LFunctions.Composition
import AnabelianGeometry.ReciprocityLaw.LFunctions.Partial
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Unconditional


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

theorem entirenessCriterion_of_noPole (C : CurveSteps) (noPole : AbelianOfNoPole) :
    EntirenessCriterion :=
  entirenessCriterion_of galoisSteps C noPole (fun _ _ _ _ _ _ _ ι h => satisfiesHasseWeil h ι)
    fun _ _ _ _ _ _ _ _ => hasEntirePartialLFunction

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
