import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.PoleOrderReduction

noncomputable section

namespace PadicSections
namespace G

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem inL_of_ge {D Df : HDiv K F} {f : F} (hD : IsDivOf K F f Df)
    (h : ∀ V : HPlace K F, -(D V) ≤ Df V) : InL D f := by
  intro V t ht
  rw [hD V t ht]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₂ V ht) ht.1).2 (h V)

variable (hu : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
  (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D)
include hu hdiv

end G
end PadicSections
