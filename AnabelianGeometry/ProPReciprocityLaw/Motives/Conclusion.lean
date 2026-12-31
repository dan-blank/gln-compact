import AbelianVarieties.UniformBounds.Main
import AnabelianGeometry.ReciprocityLaw.DeRham.Approximation
import AnabelianGeometry.ReciprocityLaw.DeRham.AxSenTate
import AnabelianGeometry.ReciprocityLaw.DeRham.HypothesesProved
import AnabelianGeometry.ProPReciprocityLaw.Motives.Main


namespace MainClauses.AnabelianReciprocity.ProP.Motives
open AnabelianReciprocityLaw.DeRham

theorem faltings_holds (p : ℕ) [Fact p.Prime] : Faltings p :=
  faltings_of_lattices p (AbelianUniformBounds.lat_of AbelianUniformBounds.leaves)

theorem globalMembersAreParts_holds {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : GlobalMembersAreParts p :=
  globalMembersAreParts hp (axSenTate p) approximation homologyIsSum_holds (deRhamRing_holds p)
    AnabelianReciprocityLaw.Jacobians.quotientOfJacobian_holds (AbelianUniformBounds.lat_of AbelianUniformBounds.leaves)

end MainClauses.AnabelianReciprocity.ProP.Motives
