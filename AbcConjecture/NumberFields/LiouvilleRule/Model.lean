import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.Foundations.WittJets.LiouvillePoints.ExactSystems
import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
import AbcConjecture.Foundations.Heights.Transfer.TilingLaws
import AbcConjecture.Foundations.Heights.LiftSum.Scale
import AbcConjecture.Foundations.Heights.Transfer.Reduction
import AbcConjecture.Foundations.Heights.ZetaClasses.OnePrime
import AbcConjecture.Foundations.WittJets.ExactJets.Existence.IntervalTiling
import AbcConjecture.Foundations.DiagonalArgument
import AbcConjecture.Foundations.Tiling

namespace AbcNumberFields.G
open AbcFoundations

theorem modelExists : ModelExists :=
  let ⟨c⟩ := Diagonal.noRingIdentity.liouvilleClass
  Tiling.model c

end AbcNumberFields.G
