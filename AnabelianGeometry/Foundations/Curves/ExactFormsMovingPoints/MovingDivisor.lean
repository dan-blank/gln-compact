import Mathlib
import AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.LocalCoefficients

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem differential_sub_algebraMap (t : F) (c : k) : dd (k := k) (t - algebraMap k F c) = dd (k := k) t := by
  simp [dd]

end G
end PadicSections
