import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.Additivity

noncomputable section

namespace PadicSections
namespace K

open B V

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem RPlaceX_one_mem {X : HDiv K L} (hX : ∀ W, 0 ≤ X W) : (1 : L) ∈ LSp X := by
  rw [CPMove_mem]
  refine inL_of_le_of_inL (D := 0) (fun W => hX W) ?_
  intro V t _
  simp

end

end K
end PadicSections
