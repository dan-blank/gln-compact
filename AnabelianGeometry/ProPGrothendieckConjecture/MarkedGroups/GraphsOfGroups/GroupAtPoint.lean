import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.EquivariantDescent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.WeightsInAnyDimension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.BallQuotientTorsion
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.RationalCoordinates
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.HodgeTateWeights.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GeometricInertiaDescent.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.DeepLevelGenus
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [Fact p.Prime]
section
variable {Q E E' : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] {κ : E →* MulAut Q} {r : E → padicAbsGaloisGroup p} {S : Set E} {S' : Set E'}
  (ι : E' →* E) (c : Continuous ι) (s : ∀ e ∈ S', ι e ∈ S)
include c s
theorem sr_ev {R : E → Prop} (h : ∀ᶠ e in 𝓝 1, e ∈ S → R e) : ∀ᶠ e in 𝓝 1, e ∈ S' → R (ι e) :=
  ((c.tendsto' 1 1 (map_one ι)).eventually h).mono fun e k m => k (s e m)
theorem weights_comp_hom (h : HasWeightsZeroOneAlong p (κ ·) r S) : HasWeightsZeroOneAlong p (κ.comp ι ·) (r ∘ ι) S' := fun O f k =>
  Submodule.span_mono (by rintro _ ⟨a, b, m, d, e⟩; exact ⟨a, b, m, d, sr_ev ι c s e⟩) (h O f k)
end
end ProPGrothendieck.MarkedSurfaceGroups
