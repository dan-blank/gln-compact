import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Section
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.IsomorphismReduction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.KernelStability
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.CurveOfTower

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem iso_holds_surface : SurfaceTowerUniqueMorphism p Q a b := iso_of p Q a b (openSubgroupsFiniteConstants_holds p) (liftsDifferByInner_holds p _ Q a b) (rep_of p _ Q) (towerMapsRestrictExtend_holds _ Q)
  (fullTowerOfCompleteCurve_of_semilinearStable p Q a b (rep_of p _ Q) (towerMapsRestrictExtend_holds _ Q) (fullTowerSemilinearStable_of p Q a b (rep_of p _ Q))) (ful_holds _ Q)
end ProPGrothendieck
