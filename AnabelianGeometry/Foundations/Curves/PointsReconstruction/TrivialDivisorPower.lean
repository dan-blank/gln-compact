import Mathlib
import AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionIsMinusOne
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.FrobeniusRelationLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G
open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem A1CoreH2_unique [IsAlgClosed k] (h : IsFunField k F) {f : F} {D E : HDiv k F} (hD : IsDivOf k F f D)
    (hE : IsDivOf k F f E) : D = E :=
  K.HyperellipticPrincipalDivisors.div_unique (K.exists_isUnif_of_isFunField₄ h) hD hE

end G
end PadicSections
