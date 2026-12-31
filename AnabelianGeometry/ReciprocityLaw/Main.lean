import AnabelianGeometry.ReciprocityLaw.DeRham.Main
import AnabelianGeometry.ReciprocityLaw.DeRham.HypothesesProved
import AnabelianGeometry.ReciprocityLaw.Layers.BaseChange
import AnabelianGeometry.ReciprocityLaw.Layers.CurveAndNonCurve
import AnabelianGeometry.ReciprocityLaw.Layers.Examples
import AnabelianGeometry.ReciprocityLaw.LocalToGlobalMain
import AnabelianGeometry.ReciprocityLaw.Motives.AbelianFromCurves
import AnabelianGeometry.ReciprocityLaw.Schemes.Main
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurveOfAbelianLayers


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem curveSteps : CurveSteps where
  layers := layersExist
  curveOverIffModel := curveOverIffModel
  curveIffCurveOver := curveIffCurveOver
  localToGlobal := localToGlobal
  curveOfWeights := Weights.curveOfWeights galoisSteps.density Step.abelianPure curveOfAbelian
  curveOfAbelianPrimes := Weights.curveOfAbelianPrimes galoisSteps.density Step.abelianPure
    (Motives.abelianFromCurves Jacobians.quotientOfJacobian_holds) curveOfAbelian
  abelianOfWeights := DeRham.abelianOfWeights galoisSteps.abelianOfBasis Step.abelianPure
    DeRham.homologyIsSum_holds DeRham.deRhamRing_holds
  baseChange := baseChange
  compatibleOfCurve := Reduction.compatibleOfCurve_holds baseChange
  weightsOfCurve := Weights.weightsOfCurve galoisSteps.density Step.chebotarev
    (Reduction.compatibleOfCurve_holds baseChange) DeRham.homologyIsSum_holds
    (Weights.constituentsAreHodgeTate_of fun ℓ _ =>
      (DeRham.deRhamRing_holds ℓ).imp fun _ => And.right)

theorem reciprocityLaw : ReciprocityLaw := reciprocityLaw_of galoisSteps curveSteps

theorem bothCasesOccur : BothCasesOccur :=
  bothCasesOccur_of curveOverIffModel curveIffCurveOver
    (exists_model_and_not_model curveSteps.compatibleOfCurve)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
