import Mathlib
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PoincareSeriesNumerator.PS
open Filter Topology

variable {G A : Type} [Group G] (X : Set A) (a : G → A → A) (j : G → A → ℂ) (μ t : A → ℝ)
structure Num : Prop where
  mem : ∀ γ, ∀ x ∈ X, a γ x ∈ X
  one : ∀ x ∈ X, a 1 x = x
  mul : ∀ γ δ, ∀ x ∈ X, a (γ * δ) x = a γ (a δ x) ∧ j (γ * δ) x = j γ (a δ x) * j δ x
  uni : ∀ γ, ∀ x ∈ X, ‖j γ x‖ * μ (a γ x) = μ x
  pos : ∀ x ∈ X, 0 < μ x ∧ 1 ≤ t x
  dec : ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ x ∈ X, μ x ^ n * t x ≤ C
  sum : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ X, (t x * t (a γ x))⁻¹ ^ c ≤ u γ
variable {X a j μ t} (K : Num X a j μ t) {h : A → ℂ} {x : A}
include K
variable (hh : ∃ (D : ℝ) (p : ℕ), ∀ y ∈ X, ‖h y‖ ≤ D * t y ^ p)
include hh
end PoincareSeriesNumerator.PS
