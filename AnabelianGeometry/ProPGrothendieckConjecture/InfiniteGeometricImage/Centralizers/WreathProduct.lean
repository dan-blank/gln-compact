import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PowerFixesFiniteSet
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.IntegralIndex
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Topology Module ProPGrothendieck.IR ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
variable {F I : Type} [Group F] (O : Subgroup F) [O.Normal]
def padicWreathProduct (p : ℕ) [Fact p.Prime] : Type := (F ⧸ O → ℤ_[p]) × F
instance w1G : Group (padicWreathProduct O p) where
  mul a b := (fun γ => a.1 γ + b.1 (γ * a.2), a.2 * b.2)
  one := (0, 1)
  inv a := (fun γ => -a.1 (γ * ↑a.2⁻¹), a.2⁻¹)
  mul_assoc a b c := Prod.ext (funext fun γ => show a.1 γ + b.1 (γ * a.2) + c.1 (γ * ↑(a.2 * b.2)) = a.1 γ + (b.1 (γ * a.2) + c.1 (γ * a.2 * b.2)) by rw [QuotientGroup.mk_mul, mul_assoc, add_assoc]) (mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (funext fun γ => show 0 + a.1 (γ * 1) = a.1 γ by simp) (one_mul a.2)
  mul_one a := Prod.ext (funext fun γ => add_zero (a.1 γ)) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (funext fun _ => neg_add_cancel _) (inv_mul_cancel a.2)
variable [TopologicalSpace F]
instance w1T : TopologicalSpace (padicWreathProduct O p) := inferInstanceAs (TopologicalSpace (_ × F))
variable [IsTopologicalGroup F] [CompactSpace F] {O}
variable [TotallyDisconnectedSpace F] {x : I → F} (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) (fr : HyperbolicCurves.njF p x)
include hF fr
omit hF fr [O.Normal]
end ProPGrothendieck.SO.C
