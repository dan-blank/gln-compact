import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.KleimanUpper
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.UpperBound

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Gens (all)
open scoped ENNReal NNReal

variable {R R₂ ι 𝔾 ℒ : Type} [Sections R] [OpField R₂] [Group 𝔾] [MulSemiringAction 𝔾 R] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {x : R →ₒ R₂}
  {𝔞 𝔟 : Gens R₂} {t u w T C : ℝ} {b : ι → ℝ} {P : ι → R} {φ : R₂ ≃+* R₂} {s : ℝ≥0} {Y : Geometry R} {D₁ : ℝ × ℝ}

def Gens.swap (𝔞 : Gens R₂) : Gens R₂ := Prod.map Prod.swap id '' 𝔞

theorem Space₂.Respects.swap (r : B.Respects ⊥ φ) : B.swap.Respects ⊥ φ :=
  ⟨image_subset_iff.2 fun p m => r.keeps.mem m, fun {𝔞 𝔠} D a _ => by
    simp only [ideal_bot, sup_bot_eq]
    rw [ideal, ideal, Gens.map, iSup_image, iSup_subtype', iSup_subtype']
    exact r.keeps.iSup (f := fun p : 𝔞 => p.1.2) (D := (·.1.1.swap)) D.swap (a ·.2)⟩

structure Levels.Side (𝓛 : Levels 𝔾 ℒ B) (Y : Space R) (x : R →ₒ R₂) (y : Bool) : Prop where
  sym : Y.Symmetric 𝔾
  strong : Y.Strong 𝔾
  copy (c : 𝔾 × 𝔾) (h : 𝔖) (f : R₂) : 𝓛.act c (h • f) = h • 𝓛.act c f
  act (c : 𝔾 × 𝔾) (s : R) : 𝓛.act c (x s) = x (cond y c.2 c.1 • s)

namespace Levels.Side
variable {𝓛 : Levels 𝔾 ℒ B}

theorem isFree {y} (k : 𝓛.Side Y.toSpace x y) (h : IsAlgebra 𝒮) {D : ι → ℝ × ℝ} (mem : ∀ l, x (P l) ∈ 𝒮 (D l)) : 𝓛.IsFree y (B.even h) (B.odd D (x <| P ·)) 1 :=
  Space₂.isFree h mem 𝓛 y k.copy fun c l => by cases y <;> simp [k.act, onSide]

variable [Finite ι] (mem : ∀ l, P l ∈ sec R (b l)) (hom : Y.Uniform 𝔾 C) (pt : 0 < t) (pu : 0 < u) (pT : 0 < T) (le : C * u ≤ T)
include mem hom pt pu pT le

end Levels.Side
end FormsAsCovers.Blur.Image
