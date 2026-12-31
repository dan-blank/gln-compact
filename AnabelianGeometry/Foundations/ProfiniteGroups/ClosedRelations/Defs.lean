import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

namespace PadicSections
namespace G

def IsProfiniteDegree {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) : Prop :=
  ∀ n : ℕ+, (∀ g h : G, (deg (g * h)).1 n = (deg g).1 n + (deg h).1 n) ∧
    IsOpen {g : G | (deg g).1 n = 0}

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

end G
end PadicSections
