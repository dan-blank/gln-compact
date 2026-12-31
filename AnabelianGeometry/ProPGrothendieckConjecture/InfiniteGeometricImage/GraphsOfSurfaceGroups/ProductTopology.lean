import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative MulAut
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (τ : Multiplicative ℤ_[p] →* MulAut Q)
@[reducible] def flT : TopologicalSpace (Q ⋊[τ] Multiplicative ℤ_[p]) := .induced SemidirectProduct.equivProd inferInstance
attribute [local instance] flT
variable (c : Continuous fun z : Multiplicative ℤ_[p] × Q => τ z.1 z.2)
include c
end
end ProPGrothendieck.SO.SurfaceGraphMultiplier
