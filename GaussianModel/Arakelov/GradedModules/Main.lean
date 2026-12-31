import GaussianModel.Arakelov.GradedModules.Supports

namespace Arakelov.Layers
open Finset Arakelov.Graded Filter Topology
open QuaternionForms (Gauge)
open scoped ENNReal NNReal

class Multipliers (R : Type) [Ring R] : Prop where
  out : ∃ _ : Algebra GaussianVarieties.Qbar R, Theta.Multipliers R

instance (R : Type) [Ring R] [Algebra GaussianVarieties.Qbar R] [Theta.Multipliers R] : Multipliers R := ⟨_, ‹_›⟩

variable (R : Type) [Ring R] [Multipliers R] (r w : ℕ)

theorem count_le_of_kills : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G) (c : G →₀ ℝ) (grid : Finset G) (α : ℝ≥0),
    x.IsRegular → ρ.Closed 𝒦 → (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ∑ j, D j = 0 → ↑c.support ⊆ x.ball w → ↑grid ⊆ x.ball w →
    (∀ j, ∀ S ∈ x.torsion μ 𝒦 w, S.Kills .univ (D j) (s j) → ‖S.count μ c 0‖ₑ ≤ α * ∑ a ∈ grid, S.length μ a) →
    ∀ T ∈ x.torsion μ 𝒦 n, (∀ a ∈ x.ball n, Tendsto (fun k : ℕ => μ (T.act a a ((∏ j, s j).1 ^ k)).range ⊥) atTop (𝓝 0)) →
      ‖T.count μ c 0‖ₑ ≤ C * α * ∑ a ∈ grid, T.size μ (x.near n {a}) :=
  have ⟨_, _⟩ := Multipliers.out (R := R); Inner.count_le_of_tendsto R r w

end Arakelov.Layers
