import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Multiplicative PowerSeries Matrix ProPGrothendieck.SO.F ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime]
def T1 (φ : ℂ_[p] →+ ℝ) (z : ℂ_[p]) : Prop := z ≠ 0 ∧ (φ z = 0 ∨ φ z = 1)
variable {Y : ClosedProPSurfaceGroup p}
variable (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) (U : Subgroup Y.Q)
end
end ProPGrothendieck.SO.A.U
