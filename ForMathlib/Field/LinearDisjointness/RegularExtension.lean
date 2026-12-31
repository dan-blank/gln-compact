import ForMathlib.Compatibility02.Lemmas

open Polynomial
open scoped TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace FunctionField

instance instIsIntegrallyClosedInSubtypeMemIntermediateFieldAlgebraicClosure : IsIntegrallyClosedIn (algebraicClosure k K) K :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)

end FunctionField

instance IsAlgClosed.isIntegrallyClosedIn {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [IsAlgClosed k] :
    IsIntegrallyClosedIn k A :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun {x} hx ↦
    minpoly.mem_range_of_degree_eq_one k x
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))⟩
