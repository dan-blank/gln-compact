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

end Arakelov.Graded
