import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MeanStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot LogarithmCommonKernel FrattiniTowerIntersection FrattiniTowerStep)
open AbsoluteGrothendieck.SurfaceGroupFreeCover (Fam Fix)
def BoundedRankOnLayersAbelian : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Subgroup Y.Q) j, IsClosed (E : Set Y.Q) → ∀ a ∈ E, ∀ b ∈ E, Commute a b ∨ ∃ W, IsOpenCharacteristicSubgroup W ∧ ∃ (l : Fin j → Y.Q → ℤ_[p]) (x : Fin j → Y.Q), (∀ i, IsZeroExtendedHom W (l i) ∧ x i ∈ E ⊓ W) ∧ (Matrix.of fun a b => l a (x b)).det ≠ 0
end ProPGrothendieck.SO.A
