import GaussianModel.FormsAsCovers.GenericFibre.Descent.SemistableFiltration
import GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound
import GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SubobjectBounds
import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.RankUpperBound
import GaussianModel.FormsAsCovers.ShearedStability.Slopes

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent FormsAsCovers.Shear ZeroObject
open FormsAsCovers.Labels (Twists)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {J : Type} {β c L : ℝ} {size : ℝ → ℕ} {W : Twists σ J β size} {A B A' B' X : D} {ν : D → ℝ}

variable (W) in
def Covered (m : ℝ) (X : D) : Prop := ∃ K P, IsExt K P X ∧ W.Regular K ∧ W.Regular P ∧ σ.mass P ≤ m

variable (back : ∀ X, σ.mass X ≤ c * σ.mass ((W.T W.last).obj X))
include back

end FormsAsCovers.GenericFibreTheory.Test
