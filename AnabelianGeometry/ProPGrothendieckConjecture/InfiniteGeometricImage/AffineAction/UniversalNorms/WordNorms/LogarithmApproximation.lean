import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {V : Subgroup Y.Q}
def l1U (V : Subgroup Y.Q) (u t : MulAut Y.Q) (a : ℕ) : Prop := Continuous u ∧ IsOpenInvariant u V ∧ (∃ m, EqOnHomology V ((pb u - 1) ^ m) 0) ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → lg u l = (a : ℂ_[p]) • lg t l
end ProPGrothendieck.SO.A
