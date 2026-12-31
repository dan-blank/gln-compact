import GaussianModel.SteinbergRankThree.Descent.Recurrence.FrameIsomorphism
import GaussianModel.SteinbergRankThree.Picard.WildClass.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Wild
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Stars Filter Finset

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] {G : HaarGroup}
  {P P' ι : Type} [MulAction G P] [MulAction G P'] [Fintype ι] {R R' : Frame Ω G P} {L : ι → Frame Ω G P} {α : ι → Profile G}
  {N : ι → Ω.Sub Unit} {k : G → ℝ} {𝓕 : Set (Frame Ω G P)}

@[simps] def Pair.image (A : Pair Ω G P) {U} (f : A.T.Iso U) : Pair Ω G P :=
  ⟨U, fun s => f.app (A.N s), f.sites ∪ A.sites, f.countable.union A.countable, f.right.trans Set.subset_union_left,
    fun s => f.app_space ▸ f.mono (A.le s), fun s => f.on_app (A.on_N s)⟩

end SteinbergRankThree.Picard.Wild
