import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Index

namespace PadicSections
namespace G

variable {l : ℕ}

def CharacterLiftingOfFree (l : ℕ) : Prop :=
  ∀ D : SdDatum l, l.Prime → freeRankFormulaByCharacters D → CgLift l D.E

end G
end PadicSections
