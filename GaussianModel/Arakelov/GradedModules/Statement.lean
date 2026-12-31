import GaussianModel.Arakelov.GradedModules.Basic

namespace Arakelov.Graded
open Finset
open QuaternionForms (Gauge)
open scoped ENNReal NNReal
variable {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} (x : 𝒜.Axes r) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ))

def Axes.torsion (n : ℕ) : Set (𝒜.Mod Λ) := {T | T ∈ 𝒦 ∧ T.Regular x (x.ball n) ∧ T.Finite μ (x.ball n)}

def Axes.tame (n : ℕ) : Set (𝒜.Mod Λ) := {T | T ∈ 𝒦 ∧ ∀ a ∈ x.ball n, T.homology μ x.form (x.from a) ≠ ⊤}

def Axes.Narrow [Fintype ι] (D : ι → G) : Prop :=
  ∃ e : ι → G, (∀ j, e j ∈ x.cone ∧ e j + D j ∈ x.cone ∧ e j - D j ∈ x.cone) ∧ x.unit - ∑ j, e j ∈ x.cone

structure Axes.IsIndex (n : ℕ) (c : G →₀ ℝ) (grid : Set G) (K α : ℝ≥0∞) (ind : 𝒜.Mod Λ → ℝ) : Prop where
  le {T} : T ∈ x.tame μ 𝒦 n → ‖ind T‖ₑ ≤ K * T.defect μ x grid
  finite {T} : T ∈ 𝒦 → T.Finite μ (x.ball (n + r + 1)) → ‖T.count μ c 0 + ind T‖ₑ ≤ α * T.size μ grid
  add {S T U} (φ : Mod.Hom S T) (ψ : T.Hom U) : S ∈ x.tame μ 𝒦 n → T ∈ x.tame μ 𝒦 n → U ∈ x.tame μ 𝒦 n → (∀ a, Mod.Short φ ψ a) →
    ‖ind T - (ind S + ind U)‖ₑ ≤ α * (S.defect μ x grid + T.defect μ x grid + U.defect μ x grid)

end Arakelov.Graded
