import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

universe u

namespace PadicSections
namespace Y

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem deg_zero_divisor₂ : HDiv.deg (0 : HDiv k F) = 0 := (degHom k F).map_zero

end Y
end PadicSections
