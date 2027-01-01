import Mathlib
import AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace DivisorClassFunctionCount

open PadicSections.B PadicSections.G.FunctionsWithSameDivisor PadicSections.G.PuncturedLineFrobeniusOrbits

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_add (D D' : HDiv ka K) : (D + D').deg = D.deg + D'.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

end DivisorClassFunctionCount
end G
end PadicSections
