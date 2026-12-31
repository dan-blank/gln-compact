import AnabelianGeometry.ProPReciprocityLaw.Reduction.Assembly
import AnabelianGeometry.ProPReciprocityLaw.Reduction.Invariance
import AnabelianGeometry.ProPReciprocityLaw.Reduction.Functoriality
import AnabelianGeometry.ProPReciprocityLaw.Reduction.PeriodLattice


namespace MainClauses.AnabelianReciprocity.ProP.Reduction

theorem toricQuotient : ToricQuotient :=
  toricQuotient_of parallelogram invariance (functoriality_of parallelogram) periodLattice

theorem goodReductionCriterion : GoodReductionCriterion := goodReductionCriterion_of toricQuotient

end MainClauses.AnabelianReciprocity.ProP.Reduction
