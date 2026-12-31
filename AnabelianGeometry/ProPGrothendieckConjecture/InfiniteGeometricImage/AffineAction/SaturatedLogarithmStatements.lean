import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (D : Subgroup (MulAut Y.Q)) (U : Subgroup Y.Q)
def SaturatedLogarithmImage : Subgroup Y.Q := .closure {y ∈ U | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ t ∈ D, lg t l = 0) → l y = 0}
def IsRootDifference (y : Y.Q) : Prop := ∃ t ∈ D, ∃ (r : ℕ) (c : Fin r → U) (i j : Fin r), (∃ N, IsUnipotentLogarithm U t N) ∧ Kb U t (SaturatedLogarithmImage D U) ∧ SO.U.HasRootsOnCharacters U t (SaturatedLogarithmImage D U) c ∧ y = c i * (c j)⁻¹
end
end ProPGrothendieck.SO.A
