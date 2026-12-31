import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements


noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

abbrev intermediateFieldConstAlgebra (k L A : Type) [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] (LY : IntermediateField L A) :
    Algebra k LY := ((algebraMap L LY).comp (algebraMap k L)).toAlgebra

end ProSigmaTower
end G
end PadicSections
