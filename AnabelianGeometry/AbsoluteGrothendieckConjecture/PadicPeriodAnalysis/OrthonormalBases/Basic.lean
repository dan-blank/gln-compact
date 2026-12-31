import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.CompletionCoordinates

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open Filter Topology

section Ultra

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

theorem norm_sum_eq_max_of_distinct_norms {ι : Type*} [DecidableEq ι] (y : ι → L) (s : Finset ι)
    (hy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≠ 0 → y j ≠ 0 → ‖y i‖ ≠ ‖y j‖) :
    (∀ i ∈ s, y i = 0) ∨ ∃ j ∈ s, ‖∑ i ∈ s, y i‖ = ‖y j‖ ∧ ∀ i ∈ s, ‖y i‖ ≤ ‖y j‖ := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    have hy' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≠ 0 → y j ≠ 0 → ‖y i‖ ≠ ‖y j‖ :=
      fun i hi j hj => hy i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    by_cases hall : ∀ i ∈ s, y i = 0
    · have h0 : ∑ i ∈ s, y i = 0 := Finset.sum_eq_zero hall
      by_cases hya : y a = 0
      · left; exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hya, hall⟩
      · right
        refine ⟨a, Finset.mem_insert_self _ _, by rw [Finset.sum_insert ha, h0, add_zero], ?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨le_rfl, fun i hi => by rw [hall i hi, norm_zero]; exact norm_nonneg _⟩
    · rcases ih hy' with h | ⟨j, hj, hs, hle⟩
      · exact absurd h hall
      have hyj : y j ≠ 0 := by
        intro hyj; apply hall; intro i hi
        have := hle i hi; rw [hyj, norm_zero] at this; exact norm_le_zero_iff.mp this
      right
      by_cases hya : y a = 0
      · refine ⟨j, Finset.mem_insert_of_mem hj, by rw [Finset.sum_insert ha, hya, zero_add]; exact hs, ?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨by rw [hya, norm_zero]; exact norm_nonneg _, hle⟩
      have hne : ‖y a‖ ≠ ‖∑ i ∈ s, y i‖ := by
        rw [hs]; exact hy a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj)) hya hyj
      have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
      rw [hs] at hmax
      rcases le_total ‖y a‖ ‖y j‖ with hl | hl
      · refine ⟨j, Finset.mem_insert_of_mem hj, by rw [Finset.sum_insert ha, hmax, max_eq_right hl], ?_⟩
        rw [Finset.forall_mem_insert]; exact ⟨hl, hle⟩
      · refine ⟨a, Finset.mem_insert_self _ _, by rw [Finset.sum_insert ha, hmax, max_eq_left hl], ?_⟩
        rw [Finset.forall_mem_insert]; exact ⟨le_rfl, fun i hi => (hle i hi).trans hl⟩

theorem normSumEqMaxOfDistinct_thm : normSumEqMaxOfDistinct L := by
  intro F n x hx f hf
  set y : Fin n → L := fun i => f i * x i with hydef
  have hy : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → y i ≠ 0 → y j ≠ 0 → ‖y i‖ ≠ ‖y j‖ := by
    intro i _ j _ hij hyi _ heq
    have hfi : f i ≠ 0 := left_ne_zero_of_mul hyi
    apply hx i j hij (f j * (f i)⁻¹) (F.mul_mem (hf j) (F.inv_mem (hf i)))
    simp only [hydef, norm_mul] at heq
    rw [norm_mul, norm_inv]
    have hfi' : ‖f i‖ ≠ 0 := norm_ne_zero_iff.mpr hfi
    field_simp
    linarith [heq]
  rcases norm_sum_eq_max_of_distinct_norms y Finset.univ hy with h | ⟨j, _, hs, hle⟩
  · have h' : ∀ i, f i * x i = 0 := fun i => h i (Finset.mem_univ i)
    change ‖∑ i, y i‖ = ⨆ i, ‖y i‖
    rw [Finset.sum_eq_zero h]
    simp [hydef, h']
  · have : Nonempty (Fin n) := ⟨j⟩
    change ‖∑ i, y i‖ = ⨆ i, ‖y i‖
    apply le_antisymm
    · rw [hs]; exact le_ciSup (f := fun i => ‖y i‖) (Set.finite_range _).bddAbove j
    · exact ciSup_le (fun i => (hle i (Finset.mem_univ i)).trans hs.symm.le)

end Ultra

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
