import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement

namespace PadicSections
namespace G

open Filter Topology

instance finiteModuleLimit_discreteTopology {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (a : L.I) :
    DiscreteTopology (L.X a) := ⟨rfl⟩

end G
end PadicSections
