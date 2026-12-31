import GaussianModel.FormsAsCovers.Bounds.BandSheaves.Defs
import GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace FormsAsCovers.Bound.Layers
open CategoryTheory Limits Real RamanujanBound
open RamanujanBound.Descent (cone toCone tri_cone)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] (σ : Stability D) {A B C E I : D} {a b κ θ : ℝ} {k : ℕ} {L : ℕ → D}

def IsImage (θ : ℝ) (f : A ⟶ B) (I : D) : Prop :=
  ∃ (k : Ker σ θ f ⟶ A) (p : A ⟶ I) (i : I ⟶ B) (q : B ⟶ σ.hi θ (cone f)), p ≫ i = f ∧ IsTri k p ∧ IsTri i q

omit [IsTriangulated D] in
theorem below_ker (θ : ℝ) (f : A ⟶ B) : σ.below (θ + π) (Ker σ θ f) := (σ.below_lo ..).shift _

namespace IsImage
variable {σ} {f : A ⟶ B} (h : IsImage σ θ f I)
include h

section
omit [IsTriangulated D]
theorem left : IsExt (Ker σ θ f) A I := let ⟨_, _, _, _, _, t, _⟩ := h; t.isExt
theorem right : IsExt I B (σ.hi θ (cone f)) := let ⟨_, _, _, _, _, _, t⟩ := h; t.isExt
theorem below (x : σ.below b A) (l : θ ≤ b := by angles) : σ.below b I := h.left.below₃ (below_ker ..) x
theorem above (y : σ.above a B) (l : a ≤ θ + π := by angles) : σ.above a I := h.right.above₁ y (σ.above_hi ..)

end

end IsImage
end FormsAsCovers.Bound.Layers
