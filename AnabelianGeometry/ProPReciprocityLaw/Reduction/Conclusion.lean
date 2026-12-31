import AnabelianGeometry.ProPReciprocityLaw.Reduction.Main
import AnabelianGeometry.ProPReciprocityLaw.Reduction.Parts
import AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate


namespace MainClauses.AnabelianReciprocity.ProP.Reduction

theorem partsHaveGoodReduction : PartsHaveGoodReduction :=
  partsHaveGoodReduction_of goodReductionCriterion Family.Varieties.torsionIsAlgebraic

end MainClauses.AnabelianReciprocity.ProP.Reduction
