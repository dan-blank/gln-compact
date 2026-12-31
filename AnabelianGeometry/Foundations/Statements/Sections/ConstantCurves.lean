import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ConstantCurveSections

open B HR

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A]

abbrev constantsToIntermediateField (T : IntermediateField L A) : kF (K := K) p →+* T :=
  (algebraMap L T).comp (algebraMap (kF (K := K) p) L)

end ConstantCurveSections
end G
end PadicSections
