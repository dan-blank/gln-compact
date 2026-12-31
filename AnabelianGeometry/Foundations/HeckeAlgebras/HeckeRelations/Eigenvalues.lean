import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AutomorphicFunction
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.LowDegree
import AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]

theorem deg_single_eq_mul_deg (x : B.HPlace ka K) (k : ℤ) : B.HDiv.deg (Finsupp.single x k : B.HDiv ka K) = k * x.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
