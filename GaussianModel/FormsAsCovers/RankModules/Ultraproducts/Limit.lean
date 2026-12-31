import GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Ultraproduct
import GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Main

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_exc_ultralimit tendsto_dist_ultralimit)

local notation "𝒰" => hyperfilter ℕ

namespace KroneckerSequence
variable {k L : ℕ → Lin} [∀ n, Tensor (k n)] [∀ n, Complete (k n)] [∀ n, Products (k n)]
  [∀ n, Tensor (L n)] [∀ n, Complete (L n)] [∀ n, Products (L n)] {ι : Type} {M : KroneckerSequence k ι} {j : ∀ n, SitedFieldEmbedding (k n) (L n)}
  {P P' X : ∀ n, (L n).Sub Unit} {Y : ∀ n, (k n).Sub Unit} {W : Set Site} {γ : ℕ → ℝ} {η η' ρ : ℝ}

theorem matched (t : Tendsto γ 𝒰 (𝓝 0)) (h : ∀ n, (M.term n).Matched (γ n)) : M.lim.Matched 0 := by
  have (n : ℕ) : ∃ e f x : Op (k n), e * e = e ∧ f * f = f ∧ Lies M.sitesᶜ e ∧ Lies M.sitesᶜ f ∧ ‖e‖ = (M.term n).l / 4 ∧ ‖f‖ = 1 / 4 ∧
      x ∈ (M.term n).ring ∧ ‖(M.term n).p * e‖ ≤ ‖(M.term n).q * f * x * ((M.term n).p * e)‖ + γ n ∧
      ‖(M.term n).q * f‖ ≤ ‖(M.term n).q * f * x * ((M.term n).p * e)‖ + γ n := by
    obtain ⟨e, f, x, a, b, c, d, u, v, m, h⟩ := h n
    obtain ⟨T, l, t, o⟩ := (lies_prod.2 ⟨c, d⟩).exists_countable
    obtain ⟨g, s, w⟩ := GaussianFoundations.exists_copy (M.term n).countable t M.countable (Set.subset_compl_iff_disjoint_left.1 l)
    have o := lies_prod.1 ((o.image g).mono w.subset_compl_left)
    refine ⟨g • e, g • f, g • x, by rw [← smul_mul', a], by rw [← smul_mul', b], o.1, o.2, by rwa [rank_smul], by rwa [rank_smul], copy_mem_ring m s, ?_⟩
    rw [← Lies.fixed (M.term n).p_mem.2 s, ← Lies.fixed (M.term n).q_mem.2 s]
    simpa only [← smul_mul', rank_smul] using h
  choose e f x a b c d u v m h h' using this
  have n := tendsto_norm_ultralimitOperator (K := k)
  refine ⟨ultralimitOperator e, ultralimitOperator f, ultralimitOperator x, (map_mul ..).symm.trans (congrArg _ (funext a)), (map_mul ..).symm.trans (congrArg _ (funext b)), lies_ultralimitOperator c,
    lies_ultralimitOperator d, tendsto_nhds_unique ((n e).congr u) (M.tendsto.div_const 4), tendsto_nhds_unique ((n f).congr v) tendsto_const_nhds,
    mem_ring.2 ⟨x, m, rfl⟩, ?_⟩
  simp only [lim_p, lim_q, ← map_mul]
  exact ⟨le_of_tendsto_of_tendsto' (n _) ((n _).add t) h, le_of_tendsto_of_tendsto' (n _) ((n _).add t) h'⟩

variable [Fintype ι]

end KroneckerSequence
end FormsAsCovers.Labels
