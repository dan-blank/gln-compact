import GaussianModel.Foundations.Laurent.Clifford.Defs
import GaussianModel.Foundations.CompactLieGroups.Defs

namespace GaussianFoundations.Laurent.Irrep
open Matrix Topology
variable {G : Type} [Group G] [TopologicalSpace G]

instance instInhabited : Inhabited (Irrep G) :=
  ⟨1, 1, continuous_const, by simp, one_pos, fun A _ => ⟨A 0 0, by ext p q; simp [Subsingleton.elim p 0, Subsingleton.elim q 0]⟩⟩

variable {m : Type} [Fintype m] [DecidableEq m]

variable [IsTopologicalGroup G] [CompactSpace G]

end GaussianFoundations.Laurent.Irrep
