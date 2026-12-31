import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpennessWithWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateJetWeights

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPoint p
  span : Pt.AlgebraicFormsSpan p
  c3 : Pt.HyperplanePointGivesBlock p
  tow : TowerProperty p

end AbsoluteGrothendieck.ClosedSurfaceTowers
