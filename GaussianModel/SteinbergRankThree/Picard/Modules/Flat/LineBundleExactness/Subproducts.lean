import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.CountableRealisation

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q R : ℕ → Set Site} {h J : ℕ} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω}
  {B : Fin J → LeafSequence 𝓕 𝓛} {C : LeafSequence 𝓕 𝓛} {c : Fin J} {s : Finset (Fin J)} {k k' : Fin J → ℕ}

variable (φ B s k) in
def partialTwigProduct : Copy v.variety := ∏ j ∈ s, (B j).copy φ (k j)

theorem partialTwigProduct_eq : partialTwigProduct φ B s k = leafSequenceProduct φ (fun j => B (s.orderEmbOfFin rfl j)) fun j => k (s.orderEmbOfFin rfl j) := by
  conv_lhs => rw [partialTwigProduct, ← s.map_orderEmbOfFin_univ rfl, Finset.prod_map]
  rfl

theorem partialTwigProduct_sites (n) : (partialTwigProduct φ B s k).sites n = ⋃ j ∈ s, (B j).sites n := by simp [partialTwigProduct, Copy.prod_sites]

namespace Fresh

variable (f : Fresh B Q)
include f

theorem restrict (d : ∀ n, ∀ j ∈ s, Disjoint ((B j).sites n) (R n)) : Fresh (fun j => B (s.orderEmbOfFin rfl j)) R :=
  ⟨fun n _ => d n _ (by simp), fun n => (f.pairwise n).comp_of_injective (RelEmbedding.injective _)⟩

theorem off_erase (s k c n) : Disjoint ((B c).sites n) (Q n ∪ (partialTwigProduct φ B (.erase s c) k).sites n) := by
  simpa [partialTwigProduct_sites, f.off] using fun j h _ => (f.pairwise n h).symm

variable (t : IsThin S φ)
include t

theorem off_partialTwigProduct (s k) : (partialTwigProduct φ B s k).Off Q := partialTwigProduct_eq (B := B) ▸ (f.restrict fun n j _ => f.off n j).leafSequenceProduct_off _ t

theorem rank_partialTwigProduct (s k) : (partialTwigProduct φ B s k).rank = ∏ j ∈ s, ((B j).copy φ 0).rank := by
  induction s using Finset.induction with
  | empty => ext; simp [partialTwigProduct, Copy.rank, show (1 : Copy v.variety).source = ⊤ from rfl, show (1 : Copy v.variety).kernel = ⊥ from rfl]
  | insert c s m e =>
    have o := (B c).off (k c) t fun n => (f.off_erase (φ := φ) s k c n).mono_right Set.subset_union_right
    rw [erase_eq_of_notMem m] at o
    rw [partialTwigProduct, prod_insert m, prod_insert m, mul_comm, ← partialTwigProduct, Copy.mul_def, o.rank_mul, e, mul_comm, (B c).rank_copy _ t, (B c).rank_copy _ t]

end Fresh

variable {X : Sheaf v.variety}

end

end SteinbergRankThree.Picard.Modules
