import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

open Classical in
def valueAtPlace (V : HPlace k N) (f : N) : k :=
  if h : ∃ a : k, V.1.valuation (f - algebraMap k N a) < 1 then h.choose else 0

variable (Cu T : Finset (HPlace k N)) (e : ℕ)

variable {Q : Type} [Group Q] [Fintype Q] (ρ : Q →* (N ≃ₐ[k] N))

end MarkedCurveModel
end G
end PadicSections
