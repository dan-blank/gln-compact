import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ModuleUpperBound

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ w c x y r : ℝ} {k : ℕ}

variable (S) in
def Square.Generates : Prop := ∀ E ≥ 0, ∀ D : ℝ × ℝ, 0 < D.1 → 0 < D.2 → S.space₂.excess {(0, 1)} (.of E fun s : S.sec E => s) (E + D) = 0

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

def Keeps (N : Space₂ S.sec) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (C t T ℓ μ : ℝ) : Prop := ∀ A, ∀ r ≤ S.vol * t ^ S.d, ∀ e ≥ 0,
  S.colength A (t, T / C) < .ofReal (r * (T / C) ^ S.d) → .ofReal (r * (3 * T + T / C) ^ S.d - e * (T / C) ^ S.d) ≤ S.colength A (t, 3 * T + T / C) →
    ∀ ε > 0, ∃ g, .ofReal (r * ℓ - e * μ - ε) ≤ (a.levels.move N g).colen Z (S.rels A) (t, T)

variable (pure : S.IsPure) (small : 𝓒.IsSmall S C₀) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ)
include a pure small sharp

end Cells.Action
end FormsAsCovers.Blur.Diagonal
