import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MeanStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (PairingVanishesOn Og)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open MulAction
structure FiniteOrbitTree (p : ℕ) (B : Type) [Group B] [TopologicalSpace B] where
  (V E : Type)
  [v1 : TopologicalSpace V] [v2 : CompactSpace V] [v3 : T2Space V] [v4 : TotallyDisconnectedSpace V] [v5 : MulAction B V] [v6 : ContinuousSMul B V]
  [e1 : TopologicalSpace E] [e2 : CompactSpace E] [e3 : T2Space E] [e4 : TotallyDisconnectedSpace E] [e5 : MulAction B E] [e6 : ContinuousSMul B E]
  (o t : E →[B] V)
  co : Continuous o ∧ Continuous t
  fin : Nonempty V ∧ Finite (orbitRel.Quotient B V) ∧ Finite (orbitRel.Quotient B E)
  con : ∀ f : V → ZMod p, IsLocallyConstant f → f ∘ t = f ∘ o → ∀ v w, f v = f w
  sur : ∀ h : E → ZMod p, IsLocallyConstant h → ∃ f : V → ZMod p, IsLocallyConstant f ∧ f ∘ t - f ∘ o = h
attribute [instance] FiniteOrbitTree.v1 FiniteOrbitTree.v2 FiniteOrbitTree.v3 FiniteOrbitTree.v4 FiniteOrbitTree.v5 FiniteOrbitTree.v6 FiniteOrbitTree.e1 FiniteOrbitTree.e2 FiniteOrbitTree.e3 FiniteOrbitTree.e4 FiniteOrbitTree.e5 FiniteOrbitTree.e6
section
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)
abbrev MarkedLevel := ProPLevel p (⋃₀ MarkedSurfaceGroups.In M.x)
variable {M}
end
end ProPGrothendieck.SO.M
