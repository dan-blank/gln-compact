import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good

variable {M M' : Type*} [Category M] [Abelian M] [SemiLength M] [Category M'] [Abelian M'] [SemiLength M'] {t u : M' → ℝ} {X Y Z : M'} {b c L L' : ℝ}

namespace IsWild

variable (h : IsWild t L)
include h

theorem add (k : IsWild u L') : IsWild (fun X => t X + u X) (L + L') :=
  ⟨add_nonneg h.1 k.1, fun s => by linarith [h.super s, k.super s], fun X Y => by rw [h.sum, k.sum]; ring, fun f => by
    rw [add_sub_add_comm, add_mul]; exact (abs_add_le ..).trans (add_le_add (h.near f) (k.near f))⟩

theorem congr (e : X ≅ Y) : t X = t Y := by simpa [sub_eq_zero] using h.near e.hom

theorem zero (z : IsZero X) : t X = 0 := by linarith [h.congr (isoBiprodZero (X := X) z), h.sum X X]

end IsWild
end FormsAsCovers.GenericFibreTheory
