import GaussianModel.SteinbergForms.FilledFibre.Forms.ValuesAndJets
import GaussianModel.SteinbergForms.FilledFibre.ToricVertices

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

class Frames.Vertex.Good {Y : Frames n K} (v : Y.Vertex) : Prop where
  sections : v.Sections
  limit : v.Saturated
  graded : ∃ l, v.Graded l ∧ ∀ k i, (l k i).side = k

namespace Fibre
variable {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) {D : Divisor n} {a : Y.Pt → Bop K}

instance : Y.gauss.Good := ⟨Y.sections, Y.limit, _, Y.graded, fun _ _ => rfl⟩
instance (b r) : (T.vertex b r).Good := ⟨T.sections b r, T.limit b r, _, T.graded b r, fun _ _ => rfl⟩

@[simp] theorem gauss_weight (y D) : Y.gauss.weight y D = Y.weight y D := by simp [Frames.List.weight, Y.gauss_metric]
end Fibre

end SteinbergForms.Filling
