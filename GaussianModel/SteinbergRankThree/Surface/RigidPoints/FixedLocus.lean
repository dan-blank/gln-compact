import GaussianModel.SteinbergRankThree.Surface.Frames
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.Variety.Systems
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {T T' : Frame Ω G P}
  {ψ θ E β : Profile G} {γ : G} {x y : P}

namespace Rigidity

def late (F : S.Ground) : Filter (Frame Ω G P) where
  sets := {s | ∃ (w : ℝ) (Z : Set Site), Z.Countable ∧ ∀ T ∈ F.frames, w ≤ T.width → Disjoint T.sites Z → T ∈ s}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, Z, c, h⟩ l => ⟨w, Z, c, fun T m a b => l (h T m a b)⟩
  inter_sets := fun ⟨w, Z, c, h⟩ ⟨w', Z', c', h'⟩ => ⟨max w w', Z ∪ Z', c.union c', by simp +contextual [h, h']⟩

variable (F : S.Ground)

instance : (late F).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨w, _, c, h⟩ =>
  let ⟨T, m, e, d⟩ := F.exists_frame_off c (w := max w 1) (by positivity); ⟨T, h T m (by simp [e]) d⟩

end Rigidity
open Rigidity

end SteinbergRankThree
