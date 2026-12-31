import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.Existence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.Part01
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.Main
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries
variable (p : ℕ) [Fact p.Prime]

theorem hypothesisOnFreeGroup_holds : FirstReductionStatement p := TruncatedLogarithm₂.log_one p

theorem cuspSectionDerivativeProperty_holds : CuspSectionDerivativeProperty p :=
  cuspSectionDerivativeProperty_of_weightOne p (TruncatedAlgebraDerivation.truncated_derivation_weight_one p) (TruncatedLogarithm₂.log_log p) (hypothesisOnFreeGroup_holds p) (TruncatedDerivation.der_ex p)

theorem eigenvectorLinearPartsSpan_of_vertexTheorem (hZ : GraphOfGroupsVertexTheorem p) : EigenvectorLinearPartsSpan p := eigenvectorLinearPartsSpan_of_derivativeProperty p hZ (cuspSectionDerivativeProperty_holds p) (TruncatedDerivation.der_ex p)

theorem conditionDOfWAtCusps_of_vertexTheorem (hZ : GraphOfGroupsVertexTheorem p) : ConditionDOfWAtCusps p := conditionDOfWAtCusps_of_linearPartsSpan p (eigenvectorLinearPartsSpan_of_vertexTheorem p hZ) (TruncatedDerivation.der_ex p)

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
