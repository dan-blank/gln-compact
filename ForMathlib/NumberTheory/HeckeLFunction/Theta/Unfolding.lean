import ForMathlib.NumberTheory.NumberField.IdealCount
import ForMathlib.NumberTheory.NumberField.IdealFactorization
import ForMathlib.NumberTheory.LSeries.EulerProductMonomials
import ForMathlib.NumberTheory.NumberField.InfinitePlaces
import ForMathlib.Analysis.Fourier.CubeUnfolding

noncomputable section
namespace HeckeLFunction
open NumberField Complex MeasureTheory Set AlgebraicNumberTheory AnalyticNumberTheory
open scoped Classical Real

variable {K : Type} [Field K] [NumberField K]

scoped instance fintypeTorsion : Fintype (Units.torsion K) := Fintype.ofFinite _

end HeckeLFunction
