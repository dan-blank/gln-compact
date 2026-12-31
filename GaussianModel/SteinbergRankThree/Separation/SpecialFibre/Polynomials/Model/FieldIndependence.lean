import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Defs
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.BezoutTransfer

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable [Datum] {K K' : Lin} [Tensor K] [Tensor K'] {𝒞 : Coords K} {j : SitedFieldEmbedding K K'}

theorem Measures.mono {l l'} (h : 𝒞.Measures l) (k : l' ≤ l) : 𝒞.Measures l' := h.imp fun _ h => ⟨h.1, h.2.mono fun _ h u v m => k (h u v m)⟩

@[simp] theorem measures_map {l} : (𝒞.map j).Measures l ↔ 𝒞.Measures l := by simp [Measures]

variable [Complete K] [Complete K']

variable (j) in
theorem IsAlgebraic.map (h : 𝒞.IsAlgebraic) : (𝒞.map j).IsAlgebraic where
  even_sup a _ e := by simpa only [← Hom.map_sup, Emb.rk_eq] using h.even_sup a e
  bezout ι _ _ := have ⟨C, p, k, V, _, v, r, b⟩ := h.bezout ι; ⟨C, p, k, V, _, v, by simp [r], b.map j⟩
  existsCountableSites a _ e := by simpa only [← SitedFieldEmbedding.map_perm, ← Hom.map_finsetInf, ← Hom.map_finsetSup, Emb.rk_eq] using h.existsCountableSites a e

end SteinbergRankThree.Separation.Coords
