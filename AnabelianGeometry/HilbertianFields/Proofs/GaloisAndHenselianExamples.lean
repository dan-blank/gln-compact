import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.GaloisAndHenselianExamples
open IntermediateField
variable {K E : Type} [Field K] [Field E] [Algebra K E]

example (k : Type) [Field k] : IsFractionRing (PowerSeries k) (LaurentSeries k) := inferInstance
example (k : Type) [Field k] : ValuationRing (PowerSeries k) := inferInstance
end HilbertianFields.HilbertianProofs.GaloisAndHenselianExamples
