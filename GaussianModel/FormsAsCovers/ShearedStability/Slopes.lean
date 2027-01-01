import GaussianModel.FormsAsCovers.ShearedStability.ShearedCentralCharge

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ τ ρ : Stability D} {δ : D → ℝ} {a b a' b' c β ω : ℝ} {A B E : D}

namespace Slopes

theorem mono (h : Slopes σ δ a b E) (l : a' ≤ a) (l' : b ≤ b') : Slopes σ δ a' b' E :=
  ⟨h.1, fun t x y => (mul_le_mul_of_nonneg_right l (rank_nonneg x)).trans (h.sub t x y),
    fun t x y => (h.quot t x y).trans (mul_le_mul_of_nonneg_right l' (rank_nonneg y))⟩

end Slopes

def Strict (σ : Stability D) (δ : D → ℝ) (β : ℝ) : Prop := ∀ ⦃E⦄, σ.Between (-(π / 4)) (π / 2 + β) E → β * σ.mass E ≤ δ E

namespace Strict

theorem add (h : Strict σ δ β) (p : 0 ≤ β) {t : D → ℝ} (k : IsTest σ t (β / 2)) : Strict σ (fun E => δ E + t E) (β / 2) :=
  fun E b => by linarith [h (E := E) b.mono, k.ge E]

end Strict
end FormsAsCovers.Shear
