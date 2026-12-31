import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Composition
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingCurve
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlace
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.VanishingCycle
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FinitelyManyNodalPlaces
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.BothWeights
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurveWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Main


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights

theorem curveAtWeights (pure : Step.AbelianPure) : CurveAtWeights :=
  curveAtWeights_of AbsoluteGrothendieck.WeakMarkings.smoothXorGraphFromWeights_holds localBasics curveOfSmooth
    (finitelyManyNodal localBasics vanishingCycle) pure

theorem curveOfWeights (density : Step.Density) (pure : Step.AbelianPure)
    (curve : Step.CurveOfAbelian) : Step.CurveOfWeights :=
  curveOfWeights_of density curve curveOfFillings fillingsInherit (curveAtWeights pure)
    localOfWeights

theorem weightsOfCurve (density : Step.Density) (chebotarev : Step.Chebotarev)
    (compatible : Step.CompatibleOfCurve) (sum : DeRham.HomologyIsSum)
    (weights : ConstituentsAreHodgeTate) : Step.WeightsOfCurve :=
  weightsOfCurve_of compatible (formsOfCurve_of sum weights) (bothWeights chebotarev density)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
