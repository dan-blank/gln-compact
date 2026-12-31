import AnabelianGeometry.ReciprocityLaw.LFunctions.Main
import AnabelianGeometry.ReciprocityLaw.LFunctions.Unconditional
import AnabelianGeometry.ReciprocityLaw.Main


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem entirenessCriterion : EntirenessCriterion :=
  LFunctions.entirenessCriterion_of_noPole curveSteps (LFunctions.abelianOfNoPole purity_and_riemann_hypothesis galoisSteps
    Step.abelianPure DeRham.homologyIsSum_holds DeRham.deRhamRing_holds)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
