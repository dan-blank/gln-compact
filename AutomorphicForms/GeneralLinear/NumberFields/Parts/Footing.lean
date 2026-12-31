import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Main
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Main
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.InducedSystems
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Criterion
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.GrowthCondition
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticExtensions
import GaussianModel.SteinbergForms.TrueCovers.Patching.Main
import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Main
import GaussianModel.Foundations.CompactLieGroups.NearestOrbitPoint
import GaussianModel.SteinbergForms.Leaf.Periods
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex
import GaussianModel.SteinbergForms.FilledFibre.Forms.Matrices
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OreCondition
import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators
import GaussianModel.SteinbergForms.FilledFibre.Restriction.ActionLimit
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.LowRank
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.EulerFactors
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.InducedConductors
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.GrowthBound
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.EllipticCurves
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.ArtinRepresentations
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.PartialFromTransfers

namespace GeneralLinearForms

class Footing : Prop where
  aut : NoTransfers.AutomorphyOverRat
  core : Descent.Core

namespace Footing
theorem second (t : AdelicTransferComparison.Transfers) : Footing := ⟨UnramifiedPlaces.automorphy_second t, MainTheorems₃.core t (MainTheorems₃.potential t)⟩

theorem fields [Footing] : Fields.EndGood := Fields.endGood GoodFieldModel.endLocal core
open RankTwo in
theorem low [Footing] (K : Type) [Field K] [NumberField K] : St_low K := low_of aut fun _ _ _ _ _ _ hE hA _ _ _ _ an => ⟨s_factors hE hA, s_cond an, s_growth an⟩
open RankTwo in
theorem two [Footing] (K : Type) [Field K] [NumberField K] : St_two K := two_of aut (low K) (s_curve K) (s_artin K)
end Footing

end GeneralLinearForms
