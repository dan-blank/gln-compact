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

variable (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {S : Finset (HPlace ka K)} {n : ℕ} {E : Finset (HDiv ka K)}
  (hE : IsEffectiveDivisorSetOfDegree S n E) {D₀ : HDiv ka K} (hD₀ : ∀ V ∈ D₀.support, V ∉ S) (hdeg : D₀.deg = (n : ℤ))
include hb hE hD₀ hdeg

end DivisorClassFunctionCount
end G
end PadicSections
