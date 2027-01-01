import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.UnramifiedRestriction
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement

noncomputable section

namespace PadicSections
namespace G

open HR

instance towerPairGroup_isTopologicalGroup {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    IsTopologicalGroup (TowerAutPairGroup l a) := isTopologicalGroup_towerAutPairGroup l a

end G
end PadicSections
