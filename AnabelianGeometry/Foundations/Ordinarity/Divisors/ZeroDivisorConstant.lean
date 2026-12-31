import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem exists_eq_algebraMap_of_isDivOf_zero₃ (hB : PadicSections.V.CurveBasicProperties.{u})
    (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (f : F) (hD : IsDivOf k F f 0) : ∃ c : k, f = algebraMap k F c := by
  obtain ⟨-, -, -, h1, -⟩ := hB k F hF
  have hL : InL (0 : HDiv k F) f := PadicSections.V.InL_of_le hD (by simp)
  exact PadicSections.V.const_of_finrank le_rfl h1 (PadicSections.V.mem_of_InL hL)

end O
end PadicSections
