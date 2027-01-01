import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.WeightsInAnyDimension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.BallQuotientTorsion
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceActionLimitTower.M AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.NodalSurfaceGroup
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem hi_z (Z : Ac Y) : ∃ χ : Z.E →* ℤ_[p]ˣ, Continuous χ ∧ ∀ e (u : ℤ_[p]ˣ), ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) u ↔ χ e = u := by
  have hS := isProPSurfaceGroup_surfaceSystem_top Y.sf
  choose z hz using fun e => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS (Z.κ e)
  have hm (l) (hl : IsHom p ⊤ l) (e) : IsHom p ⊤ fun q => l (Z.κ e q) :=
    ⟨((continuousOn_univ.1 hl.1).comp (continuous_kappa₂ e)).continuousOn, fun x _ y _ => by beta_reduce; rw [map_mul]; exact hl.2 _ trivial _ trivial⟩
  have z1 : z 1 = 1 := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz 1) fun l l' _ _ => by simp
  have zm (e f) : z (e * f) = z e * z f := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz _) fun l l' a b => by
    have := hz f _ _ (hm l a e) (hm l' b e)
    rw [hz e l l' a b] at this
    simp only [map_mul, MulAut.mul_apply]
    rw [this]; ring
  have kc (q) : Continuous fun e => Z.κ e q := by
    rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isEmbedding.continuous_iff]
    have : (Z.j ∘ fun e => Z.κ e q) = fun e => e * Z.j q * e⁻¹ := funext fun e => (Z.inn e q).1
    rw [this]; fun_prop
  have zc : Continuous z := by
    obtain ⟨l, m, a, b, o⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
    have : z = fun e => SecondMomentModules.om p (tp Y.a) (tp Y.b) (fun q => l (Z.κ e q)) fun q => m (Z.κ e q) := funext fun e => by rw [hz e l m a b, o, mul_one]
    rw [this]
    have a1 (q) := (continuousOn_univ.1 a.1).comp (kc q)
    have b1 (q) := (continuousOn_univ.1 b.1).comp (kc q)
    exact continuous_finsetSum _ fun i _ => ((a1 _).mul (b1 _)).sub ((a1 _).mul (b1 _))
  exact ⟨MonoidHom.toHomUnits ⟨⟨z, z1⟩, zm⟩, Units.continuous_iff.2 ⟨zc, by simp only [← map_inv]; exact zc.comp continuous_inv⟩, fun e u =>
    ⟨fun h => Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz e) h), fun h => h ▸ hz e⟩⟩
variable {Z : Ac Y} (W : HigherBaseExtension Z)
end ProPGrothendieck.MarkedSurfaceGroups
