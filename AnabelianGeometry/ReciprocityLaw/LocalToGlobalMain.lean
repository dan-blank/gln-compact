import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Unconditional
import AnabelianGeometry.ReciprocityLaw.Jacobians.Unconditional
import AnabelianGeometry.ReciprocityLaw.Layers.Main
import AnabelianGeometry.ReciprocityLaw.Motives.CurveOfLayers
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Unconditional


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem curveOfAbelian : Step.CurveOfAbelian :=
  curveOfAbelian_of layersExist galoisSteps.density Step.abelianPure Step.abelianCompanion
    Reduction.goodReduction_holds
    (Motives.curveOfLayers galoisSteps.density Step.chebotarev Jacobians.quotientOfJacobian_holds
      SectionsAndComplements.Jac.faltingsHolds SectionsAndComplements.Jac.weil Jacobians.classGroups_semisimple Jacobians.classGroups_tate)

theorem localToGlobal : LocalToGlobal :=
  localToGlobal_of galoisSteps.density galoisSteps.abelianOfWeil Reduction.goodReduction_holds
    curveOfAbelian

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
