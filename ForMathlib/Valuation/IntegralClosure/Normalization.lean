import ForMathlib.CommutativeAlgebra.Localization.Specialization
import ForMathlib.Field.Transcendence.Dimension
import ForMathlib.Field.Embedding
import ForMathlib.Valuation.Basic
import ForMathlib.Valuation.IntegralClosure.Basic

namespace FunctionField

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {A B : Subalgebra k K}
  {O : ValuationSubring K}

instance : IsIntegrallyClosedIn (normalization A) K :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure A K) K)

theorem normalization_le [IsIntegrallyClosedIn B K] (hAB : A ≤ B) : normalization A ≤ B :=
  fun _ ha ↦ Subring.isIntegrallyClosedIn_iff.1 ‹_›
    (ha.map_of_comp_eq (Subalgebra.inclusion hAB).toRingHom (.id K) rfl)

end FunctionField
