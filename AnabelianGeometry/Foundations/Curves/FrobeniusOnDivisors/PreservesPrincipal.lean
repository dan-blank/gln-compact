import AnabelianGeometry.Foundations.Curves.Divisors.DegreeSubSingle
import AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem dvF_eq {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    {f : F} {E : B.HDiv κ F} (hf : f ≠ 0) (hE : B.IsDivOf κ F f E) : dvF κ f = E :=
  DivisorAutomorphismAction.isDivOf_unique hF (RiemannRochSpaceMembership.isDivOf_functionDivisor hF hf) hE

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
