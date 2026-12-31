import ForMathlib.Valuation.Basic

open Polynomial

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {O : ValuationSubring L} {x : L}

theorem isIntegral_iff_forall_mem_valuationSubring :
    IsIntegral A x ↔ ∀ V : ValuationSubring L, V.IsOver A → x ∈ V := by
  refine ⟨fun hx V hV ↦ V.map_mem_of_isIntegral (.id L) hV hx, fun hx ↦ ?_⟩
  by_contra not_integral
  have : IsIntegrallyClosedIn (integralClosure A L).toSubring L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L)
  obtain ⟨V, le_V, notMem_V⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure A L).toSubring) not_integral
  exact notMem_V (hx V fun a ↦ le_V ((integralClosure A L).algebraMap_mem a))

theorem isIntegral_adjoin_iff_forall_valuationSubring {s : Set L} :
    IsIntegral (Algebra.adjoin A s) x ↔
      ∀ V : ValuationSubring L, (∀ r, algebraMap A L r ∈ V) → s ⊆ V → x ∈ V := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine forall_congr' fun V => ⟨fun h const sub => h fun b => ?_, fun h mem => h ?_ ?_⟩
  · exact Algebra.adjoin_le (S := { V.toSubring with algebraMap_mem' := const }) sub b.2
  · exact fun r => mem (algebraMap A _ r)
  · exact fun b hb => mem ⟨b, Algebra.subset_adjoin hb⟩

instance instIsPrincipalIdealRingSubtypeMemSubalgebraAdjoinSingletonSet {K B : Type*} [Field K] [CommRing B] [Algebra K B] {b : B} :
    IsPrincipalIdealRing (Algebra.adjoin K {b}) :=
  Algebra.adjoin_singleton_eq_range_aeval K b ▸
    .of_surjective _ (aeval (R := K) b).rangeRestrict_surjective
