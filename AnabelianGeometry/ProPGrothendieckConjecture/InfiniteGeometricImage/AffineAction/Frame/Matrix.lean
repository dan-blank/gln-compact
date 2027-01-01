import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x : I → Y.Q} {k s : MulAut Y.Q} {m : Y.Q → ℂ_[p]}
scoped instance fr_fd : FiniteDimensional ℚ_[p] (SenTheoryCharts.Mx I ℚ_[p]) := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix I I ℚ_[p]))
open Multiplicative
variable {O : Subgroup Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ} (tp : IsInfiniteTwistedPairMultiplier τ s q u)
include tp
end ProPGrothendieck.SO.A
