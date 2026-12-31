import GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.Main
import GaussianModel.AllRanks.CountingFunctions.Sizes
import GaussianModel.AllRanks.ShtukaLowerBound.NonincreasingFunctionsCost
import GaussianModel.AllRanks.CountingFunctions.RoughBase

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Asymptotics Lin.Sub

variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H : Count.Sizes k} {w : I → ℝ}
  {X Y : I → Ω.Sub ι} {d : ℕ} {𝒯 : Sys Ω → Prop} {φ : Scaling k}

theorem Sum.le_of_unit {F F' : SubField Ω} (p : k.HasPackings) (l : k ≤ F) (l' : k ≤ F') (h : ∀ X : Ω.Sub Unit, F X → F' X) : F ≤ F' := fun ι _ X x => by
  obtain e | e := isEmpty_or_nonempty ι
  · rw [show X = ⊤ from top_unique fun y _ => Subsingleton.elim 0 y ▸ zero_mem X]; exact F'.top
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, φ, m, o'⟩ := Class.Ample.exists_packing ⟨⟨k.closed, k.perm_mem⟩, p⟩ ι s
  refine (show F'.toClass.Ample from ⟨⟨F'.closed, F'.perm_mem⟩, p.mono l'⟩).of_inf_pow (On.indep_compl o o').base φ.base_ne_bot ?_
  rw [← φ.packs.unpack_pack]
  exact F'.toClass.unpack (l' m) (h _ (F.toClass.pack (l m) x))

variable [Complete Ω] [Unbounded (𝒰 : Filter I)] (u : H.UpLow d 𝒯) (r : k.Rich) (e : ∀ h ∈ H, φ.Scales h) (pos : ∀ i, 0 < w i)
include u r e pos

end FormsAsCovers.Tuples
