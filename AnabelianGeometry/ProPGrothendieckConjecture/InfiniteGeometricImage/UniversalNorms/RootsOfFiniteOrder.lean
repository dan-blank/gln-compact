import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Multiplicative Filter Matrix Module
open Polynomial hiding funext
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem proP_surfaceGroup₂ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
theorem u_as {T} (H : IR.ForallSurfaceGroupAutomorphisms T) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : T p Y.Q (In Y) := H p _ _ _ _ _ Y.odd proP_surfaceGroup₂ Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩)
end ProPGrothendieck.SO.U
