import GaussianModel.FormsAsCovers.Bounds.FlatModules.SubquotientLayers

noncomputable section
namespace FormsAsCovers.Bound.Flat
open Finset

variable {Λ : Type} [Ring Λ] {V V' : Values} {B W : Mod Λ V} {W' : Mod Λ V'} {b c j k : ℕ} {μ ν : ∀ ⦃V⦄, Mod Λ V → ℝ} {η A C : ℝ} {g : Λ} {Z : Set Λ}

namespace Mod.Tiles

theorem pos (h : B.Tiles j W') : 0 < j := by induction h <;> omega

end Mod.Tiles

namespace Band
variable {𝔹 : Band Λ} {L L' : (Λ → ℝ) →L[ℝ] ℝ} {v w : ℕ → Λ → ℝ}

@[simp] theorem weight_zero : 𝔹.weight W c 0 = W.corank (𝔹.y ^ c) := congrArg (W.len - W.dim ·) (sup_of_le_left (W.im_le (dvd_zero _)))

@[simp] theorem share_bot : 𝔹.share W c k ⊥ = 0 := by ext; simp [share]

def rate (L : (Λ → ℝ) →L[ℝ] ℝ) (c : ℕ) : (ℕ → Λ → ℝ) →L[ℝ] ℝ := (c : ℝ)⁻¹ • L.comp (.proj c)

end Band
end FormsAsCovers.Bound.Flat
