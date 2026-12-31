import Mathlib
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ Matrix

def ga (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (k : ℕ) : Subgroup F :=
  ((⊤ : Subgroup F).lowerCentralSeries k).topologicalClosure

end Kal
end G
end PadicSections
