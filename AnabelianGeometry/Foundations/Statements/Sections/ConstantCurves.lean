import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SheafStatement
import AnabelianGeometry.Foundations.Statements.Sections.GenusZero
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement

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
