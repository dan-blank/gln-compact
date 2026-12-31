import GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Basic

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub HardSubspace₂ Equiv

namespace Displacement
variable {K Ω : Lin} [Tensor K] [Tensor Ω] {α β : Type} [Fintype α] {N : ℕ} (𝓗 : HardSubspace K N) (e : SitedFieldEmbedding K Ω)

theorem still_graph {S P : Fin 𝓗.R → Set Site} {θ : Fin 𝓗.R → Fin 𝓗.R → Graph Ω} {T : Fin 𝓗.R → Partition Ω α} {φ : Fin 𝓗.R → α → Graph Ω}
    (card : Fintype.card α = 𝓗.m) (S_off : ∀ j, Disjoint 𝓗.S₀ (S j)) (P_off : ∀ i, Disjoint 𝓗.S₀ (P i))
    (S_S : Pairwise fun j j' => Disjoint (S j) (S j')) (P_P : Pairwise fun i i' => Disjoint (P i) (P i')) (S_P : ∀ j i, Disjoint (S j) (P i))
    (cθ : ∀ i j, IsChart (θ i j)) (θ_on : ∀ i j, On (S j ∪ P i) (θ i j)) (T_on : ∀ i, (T i).In (On (P i))) (uniform : ∀ i c c', rk (T i c) = rk (T i c'))
    (cφ : ∀ j c, IsChart (φ j c)) (φ_on : ∀ j c, On (S j) (φ j c)) (near : ∀ i j, dist (θ i j) ((T i).mix (φ j)) ≤ 1 / 𝓗.L) :
    N * Real.log 𝓗.L * displacement (𝓗.Q.image e.toEmb) (e 𝓗.U) θ ≤ 𝓗.η := by
  choose u hu using fun i j => exists_units (cθ i j)
  choose v hv using fun j c => exists_units (cφ j c)
  obtain rfl := funext₂ hu
  obtain rfl := funext₂ hv
  have o i j := (𝓗.Q_on.emb e).off (On.compl (θ_on i j) ((S_off j).union_right (P_off i)))
  obtain ⟨Ψ, h⟩ := exists_mixture (off_prod o)
  rw [displacement, ← graph_eq_total o h]
  refine 𝓗.still e ⟨S, P, S_off, P_off, S_S, P_P, S_P, u, θ_on, T, T_on, fun i c => eq_inv_of_mul_eq_one_right ?_, v, φ_on, fun i j => ?_⟩ Ψ card h
  · simpa [-Partition.sum_rk, fun c' => uniform i c' c] using (T i).sum_rk
  · have o c := (T_on i).off_of_disjoint (S_P j i) (φ_on j c)
    obtain ⟨f, h⟩ := exists_mixture o
    have := near i j
    rw [← (isMixture_iff o).1 h, Op.dist_graph] at this
    exact ⟨f, h, by linarith [show 0 ≤ ‖(u i j).1 - f‖ from rk_nonneg _]⟩

def Near (S : Set Site) (δ : ℝ) (X Y : β → α → Graph Ω) : Prop :=
  ∃ (T : Partition Ω α) (Θ : Graph Ω), (∀ c c', rk (T c) = rk (T c')) ∧ T.In (On Sᶜ) ∧ IsPacking Θ ∧ On Sᶜ Θ ∧
    ∀ b, dist (turn Θ (T.mix (X b))) (T.mix (Y b)) ≤ δ

end Displacement
open Displacement

end Maass.Anchored
