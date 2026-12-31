import AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Main
import AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.MembersAreAbelianParts
import AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.ScalarEndomorphisms
import AnabelianGeometry.ProPReciprocityLaw.Family.Main
import AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Centre
import AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Frames
import AnabelianGeometry.ProPReciprocityLaw.Index.Main
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.Main


namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands

theorem bigMembersAreNotNodal_of_periodBound {p : ℕ} [Fact p.Prime] (tate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p)
    (mumfordTate : MumfordTateTateForms.CoreGen) (bound : Bound.PeriodBound) (weil : AnabelianReciprocityLaw.Galois.AbelianIffWeil)
    (quotient : AnabelianReciprocityLaw.Motives.QuotientOfJacobian) (faltings : Motives.Faltings p) (odd : p ≠ 2) :
    BigMembersAreNotNodal p :=
  have inputs (ι : ℂ ≃+* ℂ_[p]) : Count.Periods.Inputs ι :=
    { bound
      approximation := Bound.existsApproximation
      seed := Seeds.seed
      growth := Comparison.logarithmicGrowth p
      disc := Family.discExists_holds
      centre := Family.Varieties.centreExists ι
      frames := Family.Varieties.transportsAreFrames ι (Comparison.berthelotOgus p)
      fontaine := Comparison.fontaine tate p
      specialisations := Index.specialisationsExist
      monodromy := Index.monodromyExists ι }
  bigMembersAreNotNodal_of_parts odd (fun ι => localEndomorphismsAreScalar odd (inputs ι) tate mumfordTate)
    (weilMembersAreParts_of_abelianIffWeil odd weil quotient faltings)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
