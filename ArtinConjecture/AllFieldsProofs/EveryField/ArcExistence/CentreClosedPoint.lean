import ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.GeneralClosedPoints
import ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericArcClosure
import ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open LocalAtP (PlainUniversalRingEmpty uP)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}

omit [Fact (7 ≤ p)] in
theorem pt_small {C : CompleteFieldOverPadicComplex p} {f : O →+* C} (hf : IsPoint f) : (∀ a, ‖f a‖ ≤ 1) ∧ ∀ a ∈ maximalIdeal O, ‖f a‖ < 1 := by
  obtain ⟨M, ρ, h0, h1, H⟩ := hf
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · by_contra! h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M h
    have := H 0 (a ^ m) (by simp)
    rw [map_pow, norm_pow, pow_zero, mul_one] at this
    linarith
  · have t : Filter.Tendsto (fun k => M * ρ ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M
    obtain ⟨k, hk⟩ := (t.eventually (eventually_lt_nhds (zero_lt_one' ℝ))).exists
    have := H k (a ^ k) (Ideal.pow_mem_pow ha k)
    rw [map_pow, norm_pow] at this
    by_contra! h
    linarith [one_le_pow₀ (n := k) h]

omit [Fact (7 ≤ p)] in
theorem int_norm_le {C : CompleteFieldOverPadicComplex p} [Algebra O C] (h : ∀ a : O, ‖algebraMap O C a‖ ≤ 1) {x : C} (hx : IsIntegral O x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hm, hP⟩ := hx
  by_contra! h1
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at hP
  have hlt : ‖∑ i ∈ Finset.range P.natDegree, algebraMap O C (P.coeff i) * x ^ i‖ < ‖x ^ P.natDegree‖ := by
    rcases Nat.eq_zero_or_pos P.natDegree with hz | hp
    · simp [hz]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := ‖x‖ ^ (P.natDegree - 1)) (by positivity) fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (h _)).trans (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega))
    · rw [norm_pow]; exact pow_lt_pow_right₀ h1 (by omega)
  rw [eq_neg_of_add_eq_zero_left hP, norm_neg] at hlt
  exact lt_irrefl _ hlt

omit [Fact (7 ≤ p)] in
theorem num_norm {C : CompleteFieldOverPadicComplex p} [Algebra O C] (h : ∀ a : O, ‖algebraMap O C a‖ ≤ 1) (h' : ∀ a ∈ maximalIdeal O, ‖algebraMap O C a‖ < 1)
    (N : LocalAtP.Num O (C : Type)) : (∀ x : N.Λ, ‖(x : C)‖ ≤ 1) ∧ ∀ x ∈ maximalIdeal N.Λ, ‖(x : C)‖ < 1 := by
  have le : ∀ x : N.Λ, ‖(x : C)‖ ≤ 1 := fun x => int_norm_le h ((Algebra.IsIntegral.isIntegral x).map N.Λ.val)
  refine ⟨le, fun x hx => ?_⟩
  have hr : x ∈ ((maximalIdeal O).map (algebraMap O N.Λ)).radical :=
    (radical_map_maximalIdeal (Algebra.IsIntegral.isIntegral (R := O) (A := N.Λ))).ge hx
  obtain ⟨m, hm⟩ := hr
  have key : ∀ y ∈ (maximalIdeal O).map (algebraMap O N.Λ), ‖(y : C)‖ < 1 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, ha, rfl⟩; exact h' a ha
    · simp
    · intro a b _ _ ha hb
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
    · intro a b _ hb
      show ‖(a : C) * b‖ < 1
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (le a)) hb
  have hk := key _ hm
  rw [SubmonoidClass.coe_pow, norm_pow] at hk
  by_contra! h1
  linarith [one_le_pow₀ (n := m) h1]

end ArtinAllFieldsProofs.ArcExistence
