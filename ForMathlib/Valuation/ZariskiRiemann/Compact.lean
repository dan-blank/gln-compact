import ForMathlib.Compatibility02.Lemmas
later_mathlib

open Filter Topology

namespace ValuationSubring

variable {K ι : Type*} [Field K] {O : ValuationSubring K}

theorem valuation_eq_one_iff_mem_and_inv_mem (O : ValuationSubring K) {a : K} :
    O.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ O ∧ a⁻¹ ∈ O := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (O.valuation.pos_iff.mpr ha), and_iff_right ha, le_antisymm_iff]

theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]

instance instTopologicalSpace_forMathlib : TopologicalSpace (ValuationSubring K) :=
  .generateFrom (Set.range fun c : K × Prop ↦ {O | c.1 ∈ O ↔ c.2})

theorem eventually_mem_iff (O : ValuationSubring K) (a : K) : ∀ᶠ O' in 𝓝 O, a ∈ O' ↔ a ∈ O :=
  IsOpen.eventually_mem (s := {O' | a ∈ O' ↔ a ∈ O})
    (TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_range_self (a, a ∈ O))) Iff.rfl

theorem eventually_mem {a : K} (ha : a ∈ O) : ∀ᶠ O' in 𝓝 O, a ∈ O' :=
  (O.eventually_mem_iff a).mono fun _ agree ↦ agree.2 ha

instance instCompactSpace_forMathlib : CompactSpace (ValuationSubring K) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ ↦ ?_⟩
  let limit : ValuationSubring K :=
    { carrier := {a | ∀ᶠ O : ValuationSubring K in U, a ∈ O}
      zero_mem' := .of_forall fun O ↦ O.zero_mem
      one_mem' := .of_forall fun O ↦ O.one_mem
      add_mem' ha hb := (ha.and hb).mono fun O h ↦ O.add_mem _ _ h.1 h.2
      mul_mem' ha hb := (ha.and hb).mono fun O h ↦ O.mul_mem _ _ h.1 h.2
      neg_mem' ha := ha.mono fun O ↦ O.neg_mem _
      mem_or_inv_mem' a := Ultrafilter.eventually_or.1 (.of_forall fun O ↦ O.mem_or_inv_mem a) }
  have agree (a : K) : ∀ᶠ O : ValuationSubring K in U, a ∈ O ↔ a ∈ limit := by
    by_cases mem : a ∈ limit
    · exact Eventually.mono mem fun _ h ↦ iff_of_true h mem
    · exact (Ultrafilter.eventually_not.2 mem).mono fun _ h ↦ iff_of_false h mem
  refine ⟨limit, Set.mem_univ _, TopologicalSpace.tendsto_nhds_generateFrom_iff (m := id).2 ?_⟩
  rintro _ ⟨⟨a, p⟩, rfl⟩ (iff_p : a ∈ limit ↔ p)
  exact (agree a).mono fun _ h ↦ h.trans iff_p

end ValuationSubring
