import AnabelianGeometry.CoveringTowers.Example.Assembly
import AnabelianGeometry.CoveringTowers.Example.Burau
import AnabelianGeometry.CoveringTowers.Example.Curves
import AnabelianGeometry.CoveringTowers.Example.FullImage
import AnabelianGeometry.CoveringTowers.Example.Hilbert
import AnabelianGeometry.CoveringTowers.Example.Hyperelliptic
import AnabelianGeometry.CoveringTowers.Example.Monodromy
import AnabelianGeometry.CoveringTowers.Example.Multiplier
import AnabelianGeometry.CoveringTowers.Forms.Conclusion
import AnabelianGeometry.TeichmullerForms.LGroup.Markings.RiemannExistence
import AnabelianGeometry.ReciprocityLaw.Complements.WeilPairingDuality
import Motives.AbelianVarieties.HilbertIrreducibility.OneParameter


namespace MainClauses.AnabelianReciprocity.Tower

open Example

theorem fullCurveTheorem : FullCurveTheorem :=
  fullCurveTheorem_of
    (monodromyStep_of (hilbertStep_of fun _ h K _ =>
      ShtukaTheory.Abelian.Reference.Approx.OneParameter.exists_no_root h K))
    (hyperellipticStep_of fun _ _ _ C => let ⟨Y, M, h, _⟩ := C.exists_extension_model; ⟨Y, M, h⟩)
    picardLefschetzStep fullImageStep isCurve_and_hasType

theorem multiplierTheorem : MultiplierTheorem :=
  multiplierTheorem_of AnabelianReciprocityLaw.Complements.weilPairingExists

theorem towerExistenceTheorem : TowerExistenceTheorem :=
  towerExistenceTheorem_of fullCurveTheorem multiplierTheorem curveTheorem

end MainClauses.AnabelianReciprocity.Tower
