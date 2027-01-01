import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.KleimanUpper
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.UpperBound

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Gens (all)
open scoped ENNReal NNReal

variable {R R₂ ι 𝔾 ℒ : Type} [Sections R] [OpField R₂] [Group 𝔾] [MulSemiringAction 𝔾 R] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {x : R →ₒ R₂}
  {𝔞 𝔟 : Gens R₂} {t u w T C : ℝ} {b : ι → ℝ} {P : ι → R} {φ : R₂ ≃+* R₂} {s : ℝ≥0} {Y : Geometry R} {D₁ : ℝ × ℝ}

structure Levels.Side (𝓛 : Levels 𝔾 ℒ B) (Y : Space R) (x : R →ₒ R₂) (y : Bool) : Prop where
  sym : Y.Symmetric 𝔾
  strong : Y.Strong 𝔾
  copy (c : 𝔾 × 𝔾) (h : 𝔖) (f : R₂) : 𝓛.act c (h • f) = h • 𝓛.act c f
  act (c : 𝔾 × 𝔾) (s : R) : 𝓛.act c (x s) = x (cond y c.2 c.1 • s)

end FormsAsCovers.Blur.Image
