import AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import AnabelianGeometry.ReciprocityLaw.Layers.BaseChange
import AnabelianGeometry.ReciprocityLaw.Layers.Examples
import AnabelianGeometry.ProPReciprocityLaw.Cusps.Converse
import AnabelianGeometry.ProPReciprocityLaw.Cusps.Unique


namespace MainClauses.AnabelianReciprocity.ProP

theorem Cusps.profiniteBaseChange : Cusps.ProfiniteBaseChange := fun _ _ _ _ M => M.curvePlaces_eq_univ

theorem puncturedCurvesAreGeometric : PuncturedCurvesAreGeometric :=
  Cusps.puncturedCurvesAreGeometric_of Cusps.profiniteBaseChange

theorem puncturedCurveIsUnique : PuncturedCurveIsUnique :=
  haveI := Forms.Rigidity.riemannExistence
  Cusps.puncturedCurveIsUnique_of_riemann

theorem bothCasesOccurWithCusps : BothCasesOccurWithCusps :=
  haveI := Forms.Rigidity.riemannExistence
  Cusps.bothCasesOccurWithCusps_of Cusps.profiniteBaseChange fun _ _ => AnabelianReciprocityLaw.exists_model_of_type

end MainClauses.AnabelianReciprocity.ProP
