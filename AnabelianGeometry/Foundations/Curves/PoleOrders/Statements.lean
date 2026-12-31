import Mathlib
import AnabelianGeometry.Foundations.Curves.DualCohomology.Defs

namespace PadicSections
namespace G

open PadicSections.B
open Classical

def HasPoleOrderAt {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (y : L) (n : ℤ) : Prop :=
  ∀ u : L, IsUnif c u → c.1.valuation y = c.1.valuation u ^ (-n)

def regularOffPlace {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) : Set L :=
  {y | ∀ P : HPlace k L, P ≠ c → y ∈ P.1}

noncomputable def placeMultipleDivisor {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (j : ℤ) : HDiv k L :=
  Finsupp.single c j

end G
end PadicSections
