import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Defs
import GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Configurations
import GaussianModel.SteinbergRankThree.Surface.Variety
import GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity
import GaussianModel.SteinbergRankThree.Surface.Uniqueness.Product
import GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import GaussianModel.SteinbergRankThree.Surface.Ultraproduct
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.RationalField Φ} {T : Φ → Frame Ω G P} {small : Set (Profile G)} {w ε : ℝ}

namespace Var.RationalField
open Descent.Limit (isPacking_iff turn_unit)
variable {t : Finset Φ} {s : Finset small} {A : small → Ω.Sub Unit} {Θ : Ω.Sub (Unit ⊕ Unit)}

variable (R T) in
def Good (t : Finset Φ) (s : Finset small) (ε : ℝ) (A : small → Ω.Sub Unit) : Prop := (∀ α, R.field (A α)) ∧
  ∀ φ ∈ t, ∃ U, v.Copy (T φ) U ∧ ∀ α ∈ s, dist (U.K v.pt ((R.scaling φ).app α)) (R.act φ (A α)) < ε

theorem Good.mono {t' s' δ} (h : R.Good T t s ε A) (a : t' ⊆ t) (b : s' ⊆ s) (l : ε ≤ δ) : R.Good T t' s' δ A :=
  ⟨h.1, fun φ m => (h.2 φ (a m)).imp fun _ k => ⟨k.1, fun α n => (k.2 α (b n)).trans_le l⟩⟩

end Var.RationalField
end SteinbergRankThree.Surface
