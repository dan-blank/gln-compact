import GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Defs
import GaussianModel.MaassForms.RichFields.SubfieldConstants
import GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {k : SubField Ω} {B R C Z : Ω.Sub Unit} {A A' : Ω.Sub ι}
  {q q' ε δ : ℝ} {S T : Set Site}

theorem apply_mem_pow {f : Ω.Map ι κ} (i : Indep f.graph B) {x} (m : x ∈ B.pow ι) : f x ∈ B.pow κ := by
  have : x ∈ (f.graph ⊓ B.pow _).map .fst := by rw [map_inf_pow i]; simpa using m
  obtain ⟨y, r⟩ := mem_map_fst.1 this
  obtain ⟨e, b⟩ := rel_inf.1 r
  rw [Lin.Map.rel_graph.1 e]; exact mem_pow.2 fun a => mem_pow.1 b (.inr a)

theorem preimage_sup_pow {f : Ω.Map ι κ} {Y : Ω.Sub κ} (i : Indep f.graph B) (j : Indep Y B) : f.preimage (Y ⊔ B.pow κ) = f.preimage Y ⊔ B.pow ι := by
  refine le_antisymm (fun x m => ?_) (sup_le (f.preimage_mono le_sup_left) fun x m =>
    Lin.Map.mem_preimage.2 (le_sup_right (a := Y) (apply_mem_pow i m)))
  obtain ⟨y, hy, b, hb, e⟩ := mem_sup.1 (Lin.Map.mem_preimage.1 m)
  have : Sum.elim x y ∈ Y.comap .snd ⊓ f.graph ⊔ B.pow _ := by
    rw [inf_sup_pow (by sites) i]
    exact ⟨mem_sup.2 ⟨_, by simpa using hy, 0, zero_mem _, add_zero _⟩, mem_sup.2 ⟨Sum.elim x (f x), Lin.Map.rel_graph.2 rfl, Sum.elim 0 (-b),
      mem_pow.2 (Sum.forall.2 ⟨by simp, mem_pow.1 (neg_mem hb)⟩), by ext (_ | _) <;> simp [← e]⟩⟩
  obtain ⟨a, ha, c, hc, e⟩ := mem_sup.1 this
  exact mem_sup.2 ⟨_, mem_map.2 ⟨a, ha, rfl⟩, fun i => c (.inl i), mem_pow.2 fun _ => mem_pow.1 hc _, by ext i; simpa using congr($e (.inl i))⟩

theorem preimage_pow {f : Ω.Map ι κ} (i : Indep f.graph B) : f.preimage (B.pow κ) = f.ker ⊔ B.pow ι := by
  simpa using preimage_sup_pow i (Y := ⊥) .bot_left

@[simp] theorem pow_one_copy {L : Lin} (B : L.Sub Unit) : B.pow Unit = B := by ext; rw [mem_pow]; exact ⟨(· ()), fun h _ => h⟩

variable [Complete Ω]

end Maass.Anchored
