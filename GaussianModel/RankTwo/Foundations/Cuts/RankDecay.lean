import GaussianModel.RankTwo.Foundations.Cuts.IteratedCuts
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.Variety.Hull.SourceKernel

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Lin.Sub Equiv Finset
variable {K K' : Lin} [Tensor K] [Tensor K'] {α : Type*} {S T U : Set Site} {g : α → Perm Site} {s u : Finset α} {a : α} {J M R Y Z : K.Sub Unit}

theorem excess_inf_indep (y : Indep Y M := by sites) (r : Indep R M := by sites) : exc (Y ⊓ M) R = rk M * exc Y R := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, y.rk_inf, (y.inf_left r).rk_inf]; ring

theorem sub_le_excess_inf (J : K.Sub Unit) (y : Indep Y M := by sites) (r : Indep R M := by sites) : rk M * exc Y R - exc (Y ⊓ M) J ≤ exc (Y ⊓ J) R := by
  rw [← excess_inf_indep y r, ← excess_inf_right_of_le₂ (inf_le_left : Y ⊓ M ≤ Y) J]; linarith [excess_triangle₄ (Y ⊓ M) (Y ⊓ J) R]

@[simp] theorem _root_.GaussianFoundations.Galois.SitedFieldEmbedding.map_cut (x : SitedFieldEmbedding K K') : x (cut g J s Y) = cut g (x J) s (x Y) := x.toHom.map_cut fun _ => x.map_perm ..

theorem on_cut (h : Copies S T g) (j : On (S ∪ T) J := by sites) (y : On U Y := by sites) (i : S ⊆ U := by sites)
    (k : ∀ a ∈ s, g a '' T ⊆ U := by sites) : On U (cut g J s Y) := supp_cut h j y i k

theorem excess_cut_source (h : Copies S T g) (m : On T M) (y : ∀ a ∈ s, On (g a '' T)ᶜ Y) (r : ∀ a ∈ s, On (g a '' T)ᶜ R) :
    exc (cut g M s Y) R = rk M ^ #s * exc Y R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    rw [forall_mem_insert] at y r
    have o : On (g a '' T)ᶜ (cut g M s Y) := on_cut h (On.inr m) y.1 (h.shared a).subset_compl_right fun b i =>
      (h.pairwise (ne_of_mem_of_not_mem i n)).subset_compl_right
    rw [cut_insert, Moves.act_eq_perm, excess_inf_indep (On.indep_compl (On.image m _) o).symm (On.indep_compl (On.image m _) r.1).symm, ih y.2 r.2,
      card_insert_of_notMem n, Emb.rk_eq]
    ring

namespace Spare
variable (h : Spare S T g) (m : On T M) (j : On (S ∪ T) J) (y : On S Y) (r : On S R)
include h j y

theorem off_cut (s : Finset α) : On Tᶜ (cut g J s Y) :=
  on_cut h.toCopies j (On.compl y h.disjoint.symm) h.disjoint.subset_compl_right fun a _ => (h.apart a).subset_compl_left

theorem off_cut_copy (n : a ∉ s) : On (g a '' T)ᶜ (cut g J s Y) :=
  on_cut h.toCopies j (On.compl y (h.shared a).symm) (h.shared a).subset_compl_right fun _ i => (h.pairwise (ne_of_mem_of_not_mem i n)).subset_compl_right

include m

theorem excess_cut_anti (l : J ≤ M) (i : u ⊆ s) (z : ∀ a, On (g a '' T)ᶜ Z) (r : ∀ a, On (g a '' T)ᶜ R) :
    exc (cut g J s Y ⊓ Z) R ≤ rk M ^ (#s - #u) * exc (cut g J u Y ⊓ Z) R := by
  classical
  rw [← card_sdiff_of_subset i, ← excess_cut_source h.toCopies m (fun a k => Class.inf _ (h.off_cut_copy j y (mem_sdiff.1 k).2) (z a)) fun a _ => r a, cut_inf]
  nth_rw 1 [← sdiff_union_of_subset i, cut_union]; gcongr

theorem rate_le (l : J ≤ M) (s : Finset α) : exc (cut g J s Y ⊓ M) J ≤ rk M ^ #s * exc (Y ⊓ M) J := by
  simpa using h.excess_cut_anti m j y l (empty_subset s) (Z := M) (R := J) (fun a => On.compl m (h.apart a).symm) fun a =>
    On.compl j ((h.shared a).union_left (h.apart a)).symm

include r

theorem le_excess_cut_insert [DecidableEq α] (n : a ∉ s) : rk M * exc (cut g J s Y) R - exc (cut g J s Y ⊓ M) J ≤ exc (cut g J (insert a s) Y) R := by
  have := h.off_cut j y s; have := h.disjoint
  nth_rw 2 [← On.fixed r (h.fix a)]
  rw [h.cut_insert j y n, Moves.act_eq_perm, Emb.excess_hom_eq]; exact sub_le_excess_inf J

theorem le_excess_cut (l : J ≤ M) (p : 0 < rk M) (s : Finset α) : rk M ^ #s * (exc Y R - #s / rk M * exc (Y ⊓ M) J) ≤ exc (cut g J s Y) R := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    grw [← h.le_excess_cut_insert m j y r n, ← ih, h.rate_le m j y l, card_insert_of_notMem n]
    apply le_of_eq; push_cast; field_simp; ring

end Spare
end RankTwoForms
