import AnabelianGeometry.ReciprocityLaw.Complements.Uniqueness
import AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingCurve
import AnabelianGeometry.ProPReciprocityLaw.Cusps.Schemes
import AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.MapsOfFunctionFields
import AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.CurvesOfGivenType
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Punctured
open Function AnabelianReciprocityLaw ProPGrothendieck.TowerLevels₃

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K}

variable (p X) in
def FillingsAreCurves : Prop :=
  ∀ (Y : X.Level) (X' : Extension Y.L) (g : ℕ), Y.Filling X' → 2 ≤ g → IsProSurfaceGroup p g X'.Δ →
    Nonempty (ProModel p X' Y.L)

end MainClauses.AnabelianReciprocity.ProP.Punctured
