import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionFieldStatement
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Decomposition

namespace PadicSections
namespace G

theorem constantsClosedAndFunctionField_of_functionField (hF : FunctionFieldOverClosureConstants) : ConstantsClosedAndFunctionField := by
  intro p hp ka K _ _ _ _ _ hK L hL hKL hT
  have hch := charP_closure_of_charP_base (K := K) p ka
  have hc := isAlgClosed_closureConstantField (K := K) hp
  exact ⟨hc, hF p hp ka K hK L hL hKL hT hc⟩

end G
end PadicSections
