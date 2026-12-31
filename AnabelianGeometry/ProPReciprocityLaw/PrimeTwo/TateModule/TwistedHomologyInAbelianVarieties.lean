import AnabelianGeometry.ProPReciprocityLaw.Motives.Conclusion
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.CurveApproximation
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Motives


namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open AnabelianReciprocityLaw.DeRham

theorem globalMembersAreParts_holds (p : ℕ) [Fact p.Prime] : ProP.Motives.GlobalMembersAreParts p :=
  globalMembersAreParts p (axSenTate p) approximation homologyIsSum_holds (deRhamRing_holds p)
    AnabelianReciprocityLaw.Jacobians.quotientOfJacobian_holds (AbelianUniformBounds.lat_of AbelianUniformBounds.leaves)

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
