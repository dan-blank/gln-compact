import AnabelianGeometry.ReciprocityLaw.Local.RationalCusps
import AnabelianGeometry.ReciprocityLaw.Local.BothWeights
import AnabelianGeometry.ReciprocityLaw.Local.Descent
import AnabelianGeometry.ReciprocityLaw.Local.GraphOfNodal
import AnabelianGeometry.ReciprocityLaw.Local.Composition
import AnabelianGeometry.ReciprocityLaw.Local.NodalOfGraph
import AnabelianGeometry.ReciprocityLaw.Local.Weights


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local

theorem graphsAgree (model : CurveIffModel) (p : ℕ) [Fact p.Prime] : GraphsAgree p :=
  fun hp _ _ _ _ c _ => ⟨nodal_of_isGraphOfCurves model (curveAscends p) hp c,
    fun ⟨_, _, h⟩ => isGraphOfCurves_of_nodal model (curveDescends p) c h⟩

theorem localLaw_of (model : CurveIffModel) : LocalLaw := fun p _ _ _ _ _ _ =>
  localLawOver_of model (weightsAgree p) (weightsOfCurves p) (curveDescends p) (curveAscends p)
    (graphsAgree model p)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
