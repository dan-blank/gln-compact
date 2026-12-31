import AnabelianGeometry.ProPReciprocityLaw.Cusps.Assembly
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ConditionalLawAtEveryPrime
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Cusps
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Cusps.Statement


namespace MainClauses.AnabelianReciprocity.ProP
open AnabelianReciprocityLaw

theorem Two.Inputs.proPLawWithCuspsAtEveryPrime [Forms.Rigidity.RiemannExistence] (H : Two.Inputs)
    (odd : ProPLawWithCusps) : ProPLawWithCuspsAtEveryPrime := by
  intro p K _ _ X prime
  obtain rfl | ne := eq_or_ne p 2
  · exact Cusps.isPuncturedCurve_of_isGeometric
      (Two.Count.markedMembersAgree_two_of H.curveMembersAgree H.levelsHaveBigMonodromy)
  · exact odd p K X prime ne

end MainClauses.AnabelianReciprocity.ProP
