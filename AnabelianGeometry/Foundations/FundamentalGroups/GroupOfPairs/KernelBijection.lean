import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology

noncomputable section

open Topology Filter

namespace PadicSections
namespace G
namespace HR

open B

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

@[reducible] def towerDiscreteTopology : TopologicalSpace (MarkedLineTower l a) := ⊥

attribute [local instance] towerDiscreteTopology

theorem discreteTopology_markedLineTower : DiscreteTopology (MarkedLineTower l a) := ⟨rfl⟩

attribute [local instance] discreteTopology_markedLineTower

end HR
end G
end PadicSections
