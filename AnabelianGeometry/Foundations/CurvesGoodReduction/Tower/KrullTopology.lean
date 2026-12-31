import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs

noncomputable section

open Topology Filter

namespace PadicSections
namespace V

section Tow
variable {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] {p : ℕ}

abbrev TowTop_alg : Algebra FL (TowerField₂ L F E p) :=
  ((algebraMap F (TowerField₂ L F E p)).comp (algebraMap FL F)).toAlgebra

attribute [local instance 10] TowTop_alg

end Tow

attribute [local instance 10] TowTop_alg

end V
end PadicSections
