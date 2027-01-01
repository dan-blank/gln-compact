import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.InertiaRestriction


namespace AbsoluteGrothendieck.WeakMarkings.U.W71
open AbsoluteGrothendieck.WeakMarkings.U.L0
variable (p : ℕ) [Fact p.Prime]

theorem w71_Ex : GaussFieldDataExistence p := Ex.ex_main p (AbsoluteGrothendieck.W71.GaussFieldEmbeddings.isCompatibleRootsOfUnity_eps p) (AbsoluteGrothendieck.W71.GaussFieldEmbeddings.nonempty_gaussField p)

end AbsoluteGrothendieck.WeakMarkings.U.W71
