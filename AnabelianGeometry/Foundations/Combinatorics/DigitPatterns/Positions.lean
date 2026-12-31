import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace ArcPositionSeparation

theorem md {n : ℕ} {z e d k : ℤ} (hz : z ≡ e [ZMOD n]) (he : e = d + n * k) :
    z ≡ d [ZMOD n] := by
  rw [he] at hz
  refine hz.trans ?_
  unfold Int.ModEq
  rw [Int.add_mul_emod_self_left]

end ArcPositionSeparation

end G
end PadicSections
