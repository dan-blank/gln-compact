import Mathlib
import AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldNonGapPole

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_single [IsAlgClosed k] (hF : IsFunField k F) (y : HPlace k F) (m : ℤ) :
    HDiv.deg (Finsupp.single y m) = m := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), PadicSections.V.CPDeg1_main k F hF y]
  simp

end FunctionFieldNonGapPole
end G
end PadicSections
