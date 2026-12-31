import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import ForMathlib.Compatibility.Statements
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

attribute [local instance] instMeasureSpaceUnitAddCircle

instance : IsProbabilityMeasure (dz n) := by unfold dz; infer_instance
instance : Measure.IsAddHaarMeasure (dz n) := by unfold dz; infer_instance
instance : (dz n).IsOpenPosMeasure := inferInstance

attribute [simp] evalTorus_monomial

end SchurFunctorLifts
end
end
