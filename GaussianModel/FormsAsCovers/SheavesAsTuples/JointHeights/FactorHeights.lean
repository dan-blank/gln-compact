import GaussianModel.FormsAsCovers.FibrePowers.Cover.Factor
import GaussianModel.FormsAsCovers.SheavesAsTuples.JointHeights.Main

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers
open Grand.Volume (Exact)

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {w : I → ℝ}

theorem Sum.swaps_of_exact {Ω : Lin} [Tensor Ω] [Complete Ω] (k : SubField Ω) [Exact k] : k.Swaps ⊤ := fun g R c f ι _ X _ ε p => by
  obtain ⟨θ, m, u, o, e⟩ := Exact.exchanges (k := k) {⟨X⟩} (by simp) (by simp) g R c f
  exact ⟨_, m, Op.lies_iff.1 o, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩

variable {L : Lin} [World L] [Grand.Arith L] {F : CoverField L}

end FormsAsCovers.Tuples
