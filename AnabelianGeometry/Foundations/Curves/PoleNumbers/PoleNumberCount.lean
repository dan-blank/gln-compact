import Mathlib
import AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrders

noncomputable section

namespace PadicSections
namespace G
namespace PoleNumberCount

open B PadicSections.G.PoleOrderAtPlace

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem deg_placeMultiple (hF : IsFunField k F) (c : HPlace k F) (m : ℤ) : HDiv.deg (PlaceMultipleDivisor₄ c m) = m := by
  rw [Dj_eq_single]; exact FunctionFieldNonGapPole.deg_single hF c m

end PoleNumberCount
end G
end PadicSections
