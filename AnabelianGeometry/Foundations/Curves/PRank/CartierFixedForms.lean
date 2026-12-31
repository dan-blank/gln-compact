import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

namespace PadicSections
namespace G

noncomputable section
open PadicSections.B PadicSections.O

variable (k F : Type) [Field k] [Field F] [Algebra k F]

variable {k F}

def FormDivIs (ω : KaehlerDifferential k F) (Z : HDiv k F) : Prop :=
  ∀ E : HDiv k F, FormIn E ω ↔ 0 ≤ Z + E

structure KummerCyclicCover (l : ℕ) (E : Type) [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] where
  y : E
  f : F
  pow : y ^ l = algebraMap F E f
  gen : Algebra.adjoin F {y} = ⊤
  deg : Module.finrank F E = l

end

end G
end PadicSections
