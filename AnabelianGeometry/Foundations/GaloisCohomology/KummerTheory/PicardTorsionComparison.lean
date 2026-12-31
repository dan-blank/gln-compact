import AnabelianGeometry.Foundations.Valuations.InertiaIndex.IteratedCongruencesKummer
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.KummerField

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {l p : ℕ} [NeZero l]

instance algebraClosedConstantsKummerField (p : ℕ) (y : Cl K) : Algebra (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) :=
  SubfieldInclusionAlgebra (closureConstantField_le₂ p y)

end KummerConstantField
end G
end PadicSections
