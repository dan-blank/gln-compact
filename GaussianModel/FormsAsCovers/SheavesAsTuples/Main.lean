import GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankInvariance
import GaussianModel.FormsAsCovers.SheavesAsTuples.ShadowSubspace
import GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.Main

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {ι : Type} [Fintype ι] {a : ι → Op k} {η : ℝ} {S W : Set Site}

def Mod.of (c : S.Countable) (A : Set (Op k)) : Mod k := ⟨S, c, .closure (A ∪ {a | Lies Sᶜ a}), fun h => Subring.subset_closure (.inr h)⟩

theorem Mod.IsSub.pad (h : M.IsSub j P) (c : W.Countable) : (M.pad c).IsSub j P := ⟨On.inl h.lies, fun m => h.keeps m.1⟩

variable [RamanujanBound.IsHard k] (closed : SeparablyClosed k) (h : M.IsSub j P) (letters : ∀ i, a i ∈ M.ring ∧ Lies M.sites (a i)) (pos : 0 < η)
include closed h letters pos

end FormsAsCovers.Tuples
