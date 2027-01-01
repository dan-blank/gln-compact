import GaussianModel.FormsAsCovers.RankModules.Heart.Defs
import GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import GaussianModel.FormsAsCovers.ShearedStability.Deformation

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]

namespace Twists
variable {σ : Stability D} {J : Type} {β θ l : ℝ} {size : ℝ → ℕ} (W : Twists σ J β size) {A B E M : D}

variable {W}

namespace Regular

theorem twist (h : W.Regular E) (a : J) : InHeart σ ((W.T a).obj E) := ⟨W.above_of_last a h.above, W.below_twist a h.below⟩

end Regular

namespace Good
open ZeroObject
variable {B C : W.Good M}

def zero (h : W.Regular M) : W.Good M := ⟨(0 : 0 ⟶ M), 𝟙 M, .zero_id (isZero_zero D) M, .zero (isZero_zero D), h.above⟩

end Good

end Twists
end FormsAsCovers.Labels
