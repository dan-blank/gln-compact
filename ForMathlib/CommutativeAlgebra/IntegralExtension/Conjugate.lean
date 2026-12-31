import ForMathlib.Compatibility02.Lemmas
later_mathlib

open Polynomial

instance instIsIntegralSubtypeMemSubfieldSubfieldAlgEquivSubgroupOfIsAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (G : Subgroup Gal(L/K)) : Algebra.IsIntegral (FixedPoints.subfield G L) L :=
  inferInstanceAs (Algebra.IsIntegral (IntermediateField.fixedField G) L)

instance instIsInvariantAlgEquivOfIsGalois {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] :
    Algebra.IsInvariant K Ω Gal(Ω/K) :=
  ⟨fun a ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2⟩
