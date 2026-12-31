import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.MinimalIdeal
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.FrattiniQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerWeights
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.Matrix
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsOrderKernel
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.BoundedFunctionRing
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InnerModuloSubgroup

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
structure rlC (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (t u : MulAut Y.Q) : Prop where
  tw : SO.U.IsSubgroupTower X
  oO : IsOpen (O : Set Y.Q)
  sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t
  hm : HasMultiplier₂ t 1
  vu : IsVirtuallyUnipotentOnLayers (zpowers t)
  ni : ∀ n : ℕ, n ≠ 0 → t ^ n ∉ In Y
  hu : ∃ n ≠ 0, ∃ g ∈ O, u = t ^ (n : ℕ) * conj g
  kb : Kb O u (FrattiniTowerIntersection X O)
  un : ∀ i, ∃ N, IsUnipotentLogarithm (FrattiniTowerStep X O i) u N
  bn : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ y, y ∈ SaturatedLogarithmImage (zpowers t) U ↔ y ∈ U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t l = 0 → l y = 0
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {t u : MulAut Y.Q} (h : rlC X O t u)
include h
end ProPGrothendieck.SO.A.B
