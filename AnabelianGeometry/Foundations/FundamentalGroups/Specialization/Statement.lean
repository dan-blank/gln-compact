import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Classical in
def redPt {k₁ A : Type} [Field k₁] [Field A] (O : ValuationSubring k₁) (pt : O →+* A) :
    Option k₁ → Option A
  | none => none
  | some y => if h : y ∈ O then some (pt ⟨y, h⟩) else none


end HR
end G
end PadicSections
