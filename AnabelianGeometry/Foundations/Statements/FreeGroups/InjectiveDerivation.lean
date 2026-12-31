import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G
namespace PuncturedLineSections

def Ncl {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (T : Set H) : Subgroup H := (Subgroup.normalClosure T).topologicalClosure
end PuncturedLineSections
end G
end PadicSections
