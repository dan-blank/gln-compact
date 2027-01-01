import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_pos_of_isUnif₂ (V : HPlace K F) {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

end G
end PadicSections
