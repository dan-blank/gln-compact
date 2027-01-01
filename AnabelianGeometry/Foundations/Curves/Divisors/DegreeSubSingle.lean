import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace RiemannRochSpaceMembership

open B

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem isDivOf_functionDivisor (hL : IsFunField k L) {f : L} (hf : f ≠ 0) : IsDivOf k L f (FunctionFieldLFunctionRoots.dvF k f) := by
  have h : ∃ D : HDiv k L, IsDivOf k L f D := (PadicSections.V.CBaseT_base k L hL).2.2.1 f hf
  unfold FunctionFieldLFunctionRoots.dvF; rw [dif_pos h]; exact h.choose_spec

end RiemannRochSpaceMembership

end G
end PadicSections
