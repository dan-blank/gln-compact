import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Defs
import GaussianModel.FormsAsCovers.ShtukaSquare.Density.RuzsaCovering

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety MulOpposite
open Set hiding mul_union
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F Φ : Type} [OpField K] [OpField F] [OpField Φ] [Consts K F] [Consts K Φ] {Λ γ : ℝ}

variable (K F Φ) in
structure Valuations where
  (y x : F →ₒ Φ)
  y_const (a) : y (emb K F a) = emb K Φ a
  x_const (a) : x (emb K F a) = emb K Φ a
  IsContact (E : Type) [VField E] : (Φ →ₒ E) → Prop
  integral {E : Type} [VField E] {z} : IsContact E z → ∀ a, 0 ≤ v (z (x a))

namespace Valuations
variable (𝓥 : Valuations K F Φ)

def Vanishes (γ : ℝ) (Z : Set Φ) : Prop := ∀ E [VField E] z, 𝓥.IsContact E z → Thin (7 / 8) γ (z '' span Kᵐᵒᵖ Z)

end Valuations
end FormsAsCovers.Blur.Dense
