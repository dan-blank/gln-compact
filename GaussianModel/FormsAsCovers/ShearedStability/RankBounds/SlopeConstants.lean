import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SubobjectBounds

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {δ : D → ℝ} {A B E F G K : D} {a b c β s C κ : ℝ}

structure IsSlope (σ : Stability D) (δ : D → ℝ) (β C : ℝ) : Prop extends IsTest σ δ C where
  steep : Steep σ δ β
  pos : 0 < β
  le_one : β ≤ 1
  one_le : 1 ≤ C
  ceil (E : D) : Ceil σ δ (C * σ.mass E) E
  floor (E : D) : Floor σ δ (C * σ.mass E) E
  top {K F G : D} {c : ℝ} : IsExt K F G → σ.below (π / 2) G → Ceil σ δ c F → β * σ.mass (σ.hi (π / 2) F) ≤ c + C * σ.mass K

def tilt (σ : Stability D) (δ : D → ℝ) (s : ℝ) (E : D) : ℝ := δ E - s * rank σ E

omit [IsTriangulated D] in
@[simp] theorem tilt_zero : tilt σ δ 0 = δ := funext fun _ => by simp [tilt]

end FormsAsCovers.Shear
