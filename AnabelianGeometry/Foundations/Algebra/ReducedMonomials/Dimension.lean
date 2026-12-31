import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import AnabelianGeometry.Foundations.Algebra.ReducedMonomials.Span

namespace PadicSections
namespace G

open Submodule

section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

instance finiteDimensional_reducedMonomialSpan (p n : ℕ) (c : Fin n → S) :
    FiniteDimensional k (reducedMonomialSpan (k := k) p n c) := by
  unfold reducedMonomialSpan
  exact FiniteDimensional.span_of_finite k (Set.finite_range _)

end

end G
end PadicSections
