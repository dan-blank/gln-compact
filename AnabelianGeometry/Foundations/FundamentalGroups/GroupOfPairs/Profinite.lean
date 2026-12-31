import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.DecompositionWithCusps
import AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismGroups.PointwiseTopology
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

theorem isTopologicalGroup_towerAutPairGroup : IsTopologicalGroup (TowerAutPairGroup l a) :=
  isTopologicalGroup_ringAutPairTopology (TowerAutPairSubgroup l a)

variable {l a}

end HR
end G
end PadicSections
