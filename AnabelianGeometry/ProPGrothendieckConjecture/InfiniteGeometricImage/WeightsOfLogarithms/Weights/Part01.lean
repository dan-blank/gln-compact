import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TangentMaps

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]}
variable (p) in
abbrev flL (u A : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := Tendsto (fun i : ℕ => ((p : ℚ_[p]) ^ i)⁻¹ • (u ^ p ^ i - 1)) atTop (𝓝 A)
end ProPGrothendieck.SO.F
