import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.Statements

namespace PadicSections
namespace G

open PadicSections.B

theorem place_mem_iff_iff_eq {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : HPlace k F) :
    (∀ f : F, f ∈ P.1 ↔ f ∈ Q.1) ↔ P = Q := by
  constructor
  · intro h
    apply Subtype.ext
    ext f
    exact h f
  · rintro rfl f
    exact Iff.rfl

end G
end PadicSections
