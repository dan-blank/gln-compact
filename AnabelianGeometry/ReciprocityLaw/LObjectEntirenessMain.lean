import AnabelianGeometry.ReciprocityLaw.EntirenessMain
import AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Entire
import AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Composition
import AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Pole
import AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Unramified


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem lObjectEntirenessCriterion : LObjectEntirenessCriterion :=
  LObjectEntireness.criterion_of LObjectEntireness.elementaryUnramified
    LObjectEntireness.entireInduced (LObjectEntireness.poleInduced purity_and_riemann_hypothesis) galoisSteps curveSteps
    Weights.fillingsExist Step.abelianPure DeRham.axSenTate DeRham.deRhamRing_holds
    (LFunctions.abelianOrCyclotomic galoisSteps.abelianIffWeil Step.abelianPure
      DeRham.homologyIsSum_holds DeRham.deRhamRing_holds)
    fun K _ _ X hX p _ ι hp => ((entirenessCriterion K X hX).equivalent p ι hp _ (.head _) _
      (.tail _ (.tail _ (.head _)))).1

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
