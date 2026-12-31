import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateEquations

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ Λ c₁ c₂ : ℝ}

def HasFiniteCoveringDim {T : Type} [TopologicalSpace T] (E : Set T) : Prop := ∃ N₀, ∀ U : E → Set T, (∀ h, U h ∈ 𝓝 h.1) →
  ∃ (I : ℕ) (V : Fin (I + 1) → Set T) (colour : Fin (I + 1) → Fin N₀), IsColouring E V colour ∧ ∀ i, ∃ h, V i ⊆ U h

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

structure Comes (y : Bool) (N : Space₂ S.sec) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (m : ℝ≥0) (C t T μ : ℝ) : Prop where
  free : a.levels.IsFree y N Z m
  general {D₁ Dc D : ℝ × ℝ} (w : ℝ) : cond y D₁.2 D₁.1 ≤ w → Dc = bidegree y t (w + T / C) → D = bidegree y t (w + T) → a.levels.General N Z D₁ Dc D (.ofReal (μ / (T / C) ^ S.d))

end Cells.Action
end FormsAsCovers.Blur.Diagonal
