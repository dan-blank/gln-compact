import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.TraceFormKernel

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module Polynomial Submodule ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime]
section
variable {n : ℕ} {g h : Matrix (Fin n) (Fin n) ℂ_[p]}
def logarithmConverges (g : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop := Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (g ^ p ^ k - 1)) atTop (𝓝 (lm p g))
variable {E : Type} [Group E] (β : E →* Matrix (Fin n) (Fin n) ℂ_[p]) {s : E}
variable (a : logarithmConverges (β s)) (b : logarithmConverges (β s⁻¹))
include a b
end
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)}
variable {n : ℕ} (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p])
variable {ρ}
end ProPGrothendieck.SO.F
