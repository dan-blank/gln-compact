import AnabelianGeometry.ReciprocityLaw.DeRham.Lifting
import AnabelianGeometry.ReciprocityLaw.DeRham.Subquotients
import AnabelianGeometry.ProPReciprocityLaw.Motives.ChangeOfEmbedding
import AnabelianGeometry.ProPReciprocityLaw.Motives.CurveMembers
import AnabelianGeometry.ProPReciprocityLaw.Motives.DeRham
import AnabelianGeometry.ProPReciprocityLaw.Motives.Faltings
import AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsEigenspaces
import AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembers
import AnabelianGeometry.ProPReciprocityLaw.Motives.Jacobians
import AnabelianGeometry.ProPReciprocityLaw.Motives.Assembly
import AnabelianGeometry.ProPReciprocityLaw.Motives.Subvarieties
import AnabelianGeometry.ProPReciprocityLaw.Motives.Uniformisation


namespace MainClauses.AnabelianReciprocity.ProP.Motives
open AnabelianReciprocityLaw.DeRham

variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
include hp

theorem curveMembersAreParts : CurveMembersAreParts p :=
  curveMembersAreParts_of (eigenspacesAreParts hp) changeOfEmbedding
    (curveMembersAreEigenspaces hp (jacobiansExist p))

theorem globalMembersAreParts (tate : AxSenTate p) (approximation : Approximation)
    (homology : HomologyIsSum) (ring : ∃ B : DeRhamRing p, FontaineMazur B ∧ ConstituentsAreDeRham B)
    (quotient : AnabelianReciprocityLaw.Motives.QuotientOfJacobian) (lattices : AbelianUniformBounds.LatticeUniformBounds) : GlobalMembersAreParts p := by
  obtain ⟨B, fontaineMazur, constituents⟩ := ring
  exact globalMembersAreParts_of (eigenspacesAreParts hp) changeOfEmbedding
    (globalMembersAreAbelian B fontaineMazur (subquotientsAreDeRham B tate (lifting B tate))
      (levelsAreDeRham hp tate approximation homology constituents))
    (uniformisation quotient (jacobiansExist p))
    (subquotientsAreEigenspaces hp (faltings_of_lattices p lattices))

end MainClauses.AnabelianReciprocity.ProP.Motives
