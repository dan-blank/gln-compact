import AnabelianGeometry.ProPReciprocityLaw.Main
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ConditionalLawAtEveryPrime
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Main
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.DenseSpecialisations
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.TwistedHomologyInAbelianVarieties


namespace MainClauses.AnabelianReciprocity.ProP

theorem Two.inputs : Two.Inputs where
  tate := AnabelianReciprocityLaw.DeRham.axSenTate 2
  mumfordTate := HeightLimitLattices.coreGen
  hilbert := Two.Count.Hilbert.hilbertIrreducibility
  bound := Two.SmallDisc.oneDiscBound_holds
  fontaineMazur := Two.Tate.globalMembersAreParts_holds 2

theorem proPLawAtEveryPrime : ProPLawAtEveryPrime :=
  haveI := Forms.Rigidity.riemannExistence
  Two.inputs.proPLawAtEveryPrime proPLaw

end MainClauses.AnabelianReciprocity.ProP
