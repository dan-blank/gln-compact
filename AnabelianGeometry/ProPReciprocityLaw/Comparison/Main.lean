import AnabelianGeometry.ProPReciprocityLaw.Comparison.Conjugates.Main
import AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Main
import AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Main
import AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Main
import AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Main
import AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Main
import AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Main
import AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Main


namespace MainClauses.AnabelianReciprocity.ProP.Comparison

theorem logarithmicGrowth (p : ℕ) [Fact p.Prime] : Seeds.LogarithmicGrowth p :=
  Seeds.logarithmicGrowth_of (modelExists p) (taylorClasses p)

theorem berthelotOgus (p : ℕ) [Fact p.Prime] : BerthelotOgus p :=
  berthelotOgus_of p (modelExists p) (formalMapExists p) (horizontal p) (Seeds.integralsIndependent p)

theorem fontaine (tate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p) (p : ℕ) [Fact p.Prime] :
    Fontaine p :=
  fontaine_of p (periodRingExists tate) periodMapExists (modelExists p) (formalMapExists p)
    (horizontal p)

end MainClauses.AnabelianReciprocity.ProP.Comparison
