import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Separation
import AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumTopology
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumProL
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Part01
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.UnitOrder
import AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Main

namespace PadicSections
namespace G

variable {l : ℕ}

def CharacterLiftingOfFree (l : ℕ) : Prop :=
  ∀ D : SdDatum l, l.Prime → freeRankFormulaByCharacters D → CgLift l D.E

end G
end PadicSections
