import ForMathlib.Derivation.Unramified
later_mathlib

open MulAction TensorProduct

variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E] {τ : E →ₗ[A] A} {u b : E}

variable {C : Type*} [CommRing C] [Algebra A C] {j : E →ₐ[A] C} (integral : j.IsIntegral)
  {S : Submonoid E}
include integral
