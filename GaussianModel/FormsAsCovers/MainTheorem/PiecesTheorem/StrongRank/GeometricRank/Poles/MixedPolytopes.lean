import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders Filter Topology NumberField Finset
open Robustness.Polytopes (IsHull)

variable {n : ℕ} [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] {P₀ P ι : Type} [Divisors P₀] [Divisors P] {π : P → P₀} {c : P₀ → Chain n}
  {K : Set P₀} {s θ : ℝ} {𝒰 : Submodule ℚ (P → ℝ)}

variable (c) in
def positiveProfileUnit (p : P₀) : ℝ := (c p).G (thetaUnit n 0).1

omit [Divisors P₀] in
theorem beam_eq_graph_mul_profile {p σ} (f : (c p).IsFixed) (plain : IsPlain (c p)) (on : graph (c p) σ ≠ 0) : (∀ t, graph (c p) t ≠ 0 → t = σ) ∧ positiveProfileUnit c p = graph (c p) σ * profile n σ := by
  have only := densityTime_square (c := c p) ▸ ((exists_pure n).choose_spec (s := σ) f plain (by simp) on).only
  exact ⟨only, ((hasSum_thetaUnit f (isFinite_of_graph f on) 0).unique (hasSum_single σ fun t ne => mul_eq_zero_of_left (not_imp_comm.1 (only t) ne) _)).trans (by rw [sub_zero])⟩

variable (chains : IsChains c) (pulls : Summit.Exact.Pulls π) (zone : ∀ p ∈ K, IsPlain (c p) ∧ ∃ σ, |σ - s| ≤ 1 / 10 ∧ graph (c p) σ ≠ 0)
include chains zone

end FormsAsCovers.Summit.Prime.Strong.Cancel
