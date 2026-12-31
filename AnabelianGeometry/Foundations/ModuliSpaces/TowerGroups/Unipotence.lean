import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
variable {k k' : Type} [Field k] [Field k'] {n : ℕ} (l : ℕ) (X : Cu k n) (X' : Cu k' n)
abbrev Cu.T : IntermediateField X.L X.A := twT k X.L X.A l (Set.range X.S)
end
end LabelledCurveModuli
end G
end PadicSections
