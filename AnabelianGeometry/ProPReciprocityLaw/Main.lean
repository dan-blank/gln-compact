import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.General
import AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import AnabelianGeometry.ProPReciprocityLaw.Assembly
import AnabelianGeometry.ProPReciprocityLaw.Bound.Main
import AnabelianGeometry.ProPReciprocityLaw.Density.Background
import AnabelianGeometry.ProPReciprocityLaw.Motives.Conclusion


namespace MainClauses.AnabelianReciprocity.ProP

theorem proPLaw : ProPLaw :=
  haveI := Forms.Rigidity.riemannExistence
  proPLaw_of AnabelianReciprocityLaw.DeRham.axSenTate HeightLimitLattices.coreGen Bound.periodBound
    (fun _ _ => Motives.globalMembersAreParts_holds) fun _ _ => Density.localDensity

end MainClauses.AnabelianReciprocity.ProP
