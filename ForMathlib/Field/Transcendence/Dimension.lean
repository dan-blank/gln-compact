import ForMathlib.Field.Transcendence.AlgebraicIndependent
import ForMathlib.Field.Transcendence.Basis
later_mathlib

open Cardinal IntermediateField MvPolynomial Set

section Hull

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω] {s : Set Ω} {y : ι → Ω}

namespace IntermediateField

variable (K) in
noncomputable def algebraicHull (s : Set Ω) : IntermediateField K Ω :=
  (algebraicClosure (adjoin K s) Ω).restrictScalars K

instance : IsIntegrallyClosedIn (algebraicHull K s) Ω :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure (adjoin K s) Ω) Ω)

end IntermediateField

end Hull

section Field

variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]

local instance instFaithfulSMul_forMathlib {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance

end Field
