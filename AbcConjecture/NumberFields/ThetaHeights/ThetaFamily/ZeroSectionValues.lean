module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Defs
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def IsScaleHomogeneous (m : ℕ) (F : TotalRing g) : Prop :=
  ∀ x x' : totalOpen g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem IsScaleHomogeneous.add {m : ℕ} {F G : TotalRing g} (hF : IsScaleHomogeneous m F)
    (hG : IsScaleHomogeneous m G) : IsScaleHomogeneous m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem IsScaleHomogeneous.mul {m n : ℕ} {F G : TotalRing g} (hF : IsScaleHomogeneous m F)
    (hG : IsScaleHomogeneous n G) : IsScaleHomogeneous (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

end AbcNumberFields.ThetaHeights
