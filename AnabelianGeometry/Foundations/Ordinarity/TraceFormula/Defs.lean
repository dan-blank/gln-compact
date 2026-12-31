import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def TwistedCartierOperator (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a : F)
    (ω : KaehlerDifferential k F) : KaehlerDifferential k F :=
  (⇑C)^[s] (P (a • ω))

open Classical in
def DifferentialSpaceTrace (U : KaehlerDifferential k F → KaehlerDifferential k F) (E : HDiv k F) : k :=
  if h : ∃ L : BoundedPoleForms k F E →ₗ[k] BoundedPoleForms k F E, ∀ ω, (L ω : KaehlerDifferential k F) = U ω then
    LinearMap.trace k (BoundedPoleForms k F E) h.choose
  else 0

def ReducedDivisorOfFinset₃ (S : Finset (HPlace k F)) : HDiv k F := ∑ V ∈ S, Finsupp.single V 1

end

end O
end PadicSections
