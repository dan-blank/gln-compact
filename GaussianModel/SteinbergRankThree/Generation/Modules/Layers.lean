import GaussianModel.SteinbergRankThree.Surface.Frames
import GaussianModel.SteinbergRankThree.Generation.Defs
import GaussianModel.SteinbergRankThree.Generation.Modules.CloseValues
import GaussianModel.SteinbergRankThree.Generation.Modules.EmbeddingPair
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology
open scoped Pointwise

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Sited N] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝔽 : SubField Ω} {H : Set G} {ι : Type} [Finite ι] {A B ψ : Profile G} {T T' : Frame Ω G P}

variable (v) in
def wide : Filter (Frame Ω G P) where
  sets := {s | ∃ (w : ℝ) (R : Set Site), R.Countable ∧ ∀ T ∈ v.frames, w ≤ T.width → Disjoint T.sites R → T ∈ s}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, R, c, h⟩ l => ⟨w, R, c, fun T m a b => l (h T m a b)⟩
  inter_sets := fun ⟨w, R, c, h⟩ ⟨w', R', c', h'⟩ => ⟨max w w', R ∪ R', c.union c', by simp_all⟩

instance : (wide v).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨w, _, c, h⟩ =>
  let ⟨T, m, e, d⟩ := v.exists_frame_off c (lt_max_of_lt_right (b := w) one_pos); ⟨T, h T m (by simp [e]) d⟩

end SteinbergRankThree.CoordinateGeneration.Modules
