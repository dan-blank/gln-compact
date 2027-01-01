import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs

namespace FormsAsCovers.Rate.Seed
open GaussianFoundations.Laurent QuaternionForms Set
open scoped Pointwise

variable {K ι : Type} [OpField K] [Fintype ι] (𝒮 : ℕ → Set K) (ξ : K)

variable (K) in
abbrev Sub (V : Type) [AddCommGroup V] [Module Kᵐᵒᵖ V] := Submodule Kᵐᵒᵖ V

abbrev op (s : K) : Module.End Kᵐᵒᵖ (ι → K) := Module.toModuleEnd Kᵐᵒᵖ (ι → K) s

structure IsRows (Z : ℕ → ℕ → Sub K (ι → K)) : Prop where
  fg (j y) : (Z j y).FG
  mul {n s j y v} : s ∈ 𝒮 n → v ∈ Z j y → s • v ∈ Z (j + n) y
  succ {j y v} : v ∈ Z j y → v ∈ Z j (y + 1) ∧ ξ • v ∈ Z j (y + 1)

variable (ι) in
structure Rows where
  (Y Z : ℕ → ℕ → Sub K (ι → K))
  le : Y ≤ Z
  left : IsRows 𝒮 ξ Y
  right : IsRows 𝒮 ξ Z

namespace Rows
variable {𝒮 ξ} (M : Rows ι 𝒮 ξ)

structure Thin (C J : ℕ) (m ω : ℝ) : Prop where
  size : ∀ j ≤ C, ∀ y ≤ C * J, Rk (M.Z j y) (M.Y j y) ≤ .ofReal m
  thin : ∀ j ≤ C, ∀ y ≤ C * J, ∀ s ∈ AddSubgroup.closure (𝒮 4 * (ξ ^ ·) '' Iic J), IsUnit s →
    Rk (M.Z j y ⊓ (M.Y (j + 4) (y + J)).comap (op s)) (M.Y j y) + Rk (M.Z (j + 4) (y + J)) ((M.Z j y).map (op s) ⊔ M.Y (j + 4) (y + J)) ≤ .ofReal ω

end Rows

end FormsAsCovers.Rate.Seed
