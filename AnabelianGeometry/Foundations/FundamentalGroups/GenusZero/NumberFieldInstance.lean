import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

instance towerPairGroup_isTopologicalGroup {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    IsTopologicalGroup (TowerAutPairGroup l a) := isTopologicalGroup_towerAutPairGroup l a

end G
end PadicSections
