import AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import AnabelianGeometry.ReciprocityLaw.Layers.Examples
import AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.DivisibilityOfJacobians
import AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.ConditionalCurveFromFillings


namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

theorem puncturedCurveOfCurveFillings_at_every_prime (p : ℕ) [Fact p.Prime] : PuncturedCurveOfCurveFillings p :=
  haveI := Forms.Rigidity.riemannExistence
  Gluing.puncturedCurveOfCurveFillings_of_jacobiansAreDivisible (fun _ _ => AnabelianReciprocityLaw.exists_model_of_type) Gluing.jacobiansAreDivisible

end MainClauses.AnabelianReciprocity.ProP.Dyadic
