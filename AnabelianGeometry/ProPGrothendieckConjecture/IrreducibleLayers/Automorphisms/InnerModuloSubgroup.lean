import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormalSubgroupDescentDefs
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q)
variable {p}
theorem injective_units_to_mulAut : Function.Injective (meK : (meM Q)ˣ →* MulAut Q) := fun _ _ r => Units.ext (endomorphism_coe_injective (funext fun x => DFunLike.congr_fun r x))
end
end ProPGrothendieck.IR
