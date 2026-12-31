import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps
import AnabelianGeometry.Foundations.Curves.DivisorModification.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_add₈ (D E : HDiv k F) : (D + E).deg = D.deg + E.deg :=
  (degHom k F).map_add D E

theorem divisor_deg_sub₈ (D E : HDiv k F) : (D - E).deg = D.deg - E.deg :=
  (degHom k F).map_sub D E

theorem divisor_deg_zsmul₅ (m : ℤ) (D : HDiv k F) : (m • D).deg = m * D.deg := by
  show degHom k F (m • D) = m * degHom k F D
  rw [map_zsmul, smul_eq_mul]

end

end G
end PadicSections
