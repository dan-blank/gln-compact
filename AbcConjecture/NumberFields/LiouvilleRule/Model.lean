import AbcConjecture.NumberFields.LiouvilleRule.Statements
import AbcConjecture.Foundations.Heights.Transfer.TilingLaws
import AbcConjecture.Foundations.WittJets.ExactJets.Existence.IntervalTiling
import AbcConjecture.Foundations.Heights.ZetaClasses.TameLift
import AbcConjecture.Foundations.DiagonalArgument
import AbcConjecture.Foundations.Tiling

namespace AbcNumberFields.G
open AbcFoundations

theorem modelExists : ModelExists :=
  let ⟨c⟩ := Diagonal.noRingIdentity.liouvilleClass
  Tiling.model c

end AbcNumberFields.G
