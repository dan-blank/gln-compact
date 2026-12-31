import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CyclicSubgroupClosure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def zc (g : G) : Subgroup G := (Subgroup.zpowers g).topologicalClosure

end CyclicSubgroupClosure
end G
end PadicSections

end
