import AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.AsymmetricCurveAndTower
import AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.BranchedCover
import AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.JohnsonElement
import AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.TrigonalMonodromy
import AnabelianGeometry.CoveringTowers.Example.Conclusion


namespace MainClauses.AnabelianReciprocity.Tower

open Tower.Example Exact.Curve

theorem asymmetricCurveTheorem : AsymmetricCurveTheorem :=
  asymmetricCurveTheorem_of
    (monodromyStep_of (hilbertStep_of fun _ h K _ =>
      ShtukaTheory.Abelian.Reference.Approx.OneParameter.exists_no_root h K))
    (coverWithoutAutomorphismsHasModel_of_modelsExist fun _ _ _ C => let ⟨Y, M, h, _⟩ := C.exists_extension_model; ⟨Y, M, h⟩)
    trigonal_vanishingCycles_and_johnsonElement fullImageStep isAsymmetric_of_hasJohnsonElement multiplierTheorem isCurve_and_hasType

theorem asymmetricTowerTheorem : AsymmetricTowerTheorem :=
  asymmetricTowerTheorem_of_asymmetricCurveTheorem asymmetricCurveTheorem curveTheorem

end MainClauses.AnabelianReciprocity.Tower
