import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.ConstantField
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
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
