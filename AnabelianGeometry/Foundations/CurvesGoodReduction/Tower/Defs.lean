import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

noncomputable section

namespace PadicSections
namespace V

variable (L FL F E : Type) [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E]

abbrev TowerField₂ (p : ℕ) : IntermediateField F E := K.S3M (AlgebraicClosure L) F E p

variable {L FL F E}

end V
end PadicSections
