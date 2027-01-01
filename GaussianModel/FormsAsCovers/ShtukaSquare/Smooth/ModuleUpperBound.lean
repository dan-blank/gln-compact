import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateEquations

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ Λ c₁ c₂ : ℝ}

def HasFiniteCoveringDim {T : Type} [TopologicalSpace T] (E : Set T) : Prop := ∃ N₀, ∀ U : E → Set T, (∀ h, U h ∈ 𝓝 h.1) →
  ∃ (I : ℕ) (V : Fin (I + 1) → Set T) (colour : Fin (I + 1) → Fin N₀), IsColouring E V colour ∧ ∀ i, ∃ h, V i ⊆ U h

end FormsAsCovers.Blur.Diagonal
