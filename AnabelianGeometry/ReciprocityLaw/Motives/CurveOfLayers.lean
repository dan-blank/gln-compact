import AnabelianGeometry.ReciprocityLaw.Motives.Main
import AnabelianGeometry.ReciprocityLaw.Motives.Rational
import AnabelianGeometry.ReciprocityLaw.Motives.CohomologyTrace
import AnabelianGeometry.ReciprocityLaw.Motives.Kummer
import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part03


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives

theorem curveOfLayers (density : Step.Density) (chebotarev : Step.Chebotarev)
    (quotient : QuotientOfJacobian) (faltings : Jacobians.FaltingsHolds) (weil : AbelianCuspForms.Weil)
    (semisimple : ProPGrothendieck.FW.F1) (tate : ProPGrothendieck.FW.F2) : Step.CurveOfLayers :=
  curveOfLayers_of density chebotarev (rationalCombination quotient faltings weil)
    (cohomologyTrace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L.kummer_cyclotomic) (ProPGrothendieck.MonodromyTensorLemmas.monodromy_lemma4 semisimple tate).2.2

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
