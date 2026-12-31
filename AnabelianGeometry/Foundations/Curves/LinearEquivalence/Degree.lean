import Mathlib
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

namespace PadicSections
namespace G

open B

theorem principalDivisorDegreeZeroAlgClosed_holds : PrincipalDivisorDegreeZeroAlgClosed := by
  intro k F _ _ _ _ hF D hD
  exact PadicSections.K.deg_principal_eq_zero k F hF D hD

end G
end PadicSections
