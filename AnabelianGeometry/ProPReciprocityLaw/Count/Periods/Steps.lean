import AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Steps
import AnabelianGeometry.ProPReciprocityLaw.Index.DiscSteps
import AnabelianGeometry.ProPReciprocityLaw.Index.MainTheorem
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Steps


namespace MainClauses.AnabelianReciprocity.ProP.Count.Periods

structure Inputs {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : Prop where
  bound : Bound.PeriodBound
  approximation : Bound.ExistsApproximation
  seed : MumfordTateTateForms.LG.LevelRing.Seed
  growth : Seeds.LogarithmicGrowth p
  disc : Family.DiscExists
  centre : Family.Varieties.CentreExists ι
  frames : Family.Varieties.TransportsAreFrames ι
  fontaine : Comparison.Fontaine p
  specialisations : Index.SpecialisationsExist
  monodromy : Index.MonodromyExists ι

end MainClauses.AnabelianReciprocity.ProP.Count.Periods
