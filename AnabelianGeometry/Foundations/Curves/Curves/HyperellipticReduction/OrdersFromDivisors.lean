import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

section
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem isDivOf_mul₁₄ {h h' : F} {D D' : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D)
    (hD' : PadicSections.B.IsDivOf K F h' D') : PadicSections.B.IsDivOf K F (h * h') (D + D') := fun V t ht => by
  rw [map_mul, hD V t ht, hD' V t ht, Finsupp.add_apply, zpow_add₀ (PadicSections.B.Voc_unif_ne_zero V ht)]

end

end K
end PadicSections

end
