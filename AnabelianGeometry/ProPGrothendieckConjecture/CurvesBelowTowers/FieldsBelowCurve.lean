import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
theorem intermediateField_fg_of_finiteDimensional (E : IntermediateField F Ω) [FiniteDimensional F E] : E.FG :=
  fg_of_fg_toSubalgebra _ (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 (show Module.Finite F E.toSubalgebra.toSubmodule from ‹_›)))
theorem ringEquiv_fixes_adjoin_of_fixes_generators (σ : Ω ≃+* Ω) (S : Set Ω) (h0 : ∀ c, σ (algebraMap F Ω c) = algebraMap F Ω c) (hS : ∀ x ∈ S, σ x = x) :
    ∀ x ∈ adjoin F S, σ x = x := by
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c => exact h0 c
  | add x y _ _ h1 h2 => rw [map_add, h1, h2]
  | inv x _ h1 => rw [map_inv₀, h1]
  | mul x y _ _ h1 h2 => rw [map_mul, h1, h2]
theorem mem_nhds_one_galois_iff_exists_finset [Algebra.IsAlgebraic F Ω] (U : Set (Ω ≃ₐ[F] Ω)) :
    U ∈ nhds 1 ↔ ∃ S : Finset Ω, ∀ σ : Ω ≃ₐ[F] Ω, (∀ x ∈ S, σ x = x) → σ ∈ U := by
  rw [krullTopology_mem_nhds_one_iff]
  constructor
  · rintro ⟨E, hE, hU⟩
    obtain ⟨S, rfl⟩ := intermediateField_fg_of_finiteDimensional E
    refine ⟨S, fun σ hσ => hU ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    exact ringEquiv_fixes_adjoin_of_fixes_generators σ.toRingEquiv S σ.commutes hσ
  · rintro ⟨S, hS⟩
    refine ⟨adjoin F (S : Set Ω), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun σ hσ => hS σ fun x hx => ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact hσ x (subset_adjoin _ _ hx)
theorem isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero (h1 : Algebra.trdeg F Ω = 1) (E : IntermediateField F Ω) (hE : Algebra.trdeg F E ≠ 0) :
    Algebra.IsAlgebraic E Ω := by
  rw [← trdeg_eq_zero_iff]
  by_contra h
  have h2 := trdeg_add_eq F E (A := Ω)
  rw [h1] at h2
  have : (1 : Cardinal) + 1 ≤ 1 := by
    calc (1 : Cardinal) + 1 ≤ Algebra.trdeg F E + Algebra.trdeg E Ω :=
          add_le_add (Cardinal.one_le_iff_ne_zero.2 hE) (Cardinal.one_le_iff_ne_zero.2 h)
      _ = 1 := h2
  norm_num at this
theorem Cv_of_le_of_trdeg_eq_one {L M : IntermediateField F Ω} {C : Set (ValuationSubring L)} (hL : Cv L C) (hML : M ≤ L)
    (hM : Algebra.trdeg F M = 1) : Cv M ∅ := by
  obtain ⟨⟨S0, hS0⟩, h1, hb, ha, -⟩ := hL
  have hΩ : Algebra.trdeg F Ω = 1 := by
    rw [← trdeg_add_eq F L (A := Ω), h1, trdeg_eq_zero_iff.2 ha, add_zero]
  have hM0 : Algebra.trdeg F M ≠ 0 := by rw [hM]; exact one_ne_zero
  refine ⟨?_, hM, ?_, isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero hΩ M hM0, Set.finite_empty⟩
  · obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 hM0).transcendental
    have ht' : ¬ IsAlgebraic F (t : Ω) := fun h => ht (IntermediateField.isAlgebraic_iff.2 h)
    have hE : Algebra.trdeg F (adjoin F {(t : Ω)}) ≠ 0 := trdeg_ne_zero_iff.2
      ⟨⟨⟨t, subset_adjoin _ _ rfl⟩, fun h => ht' (by simpa using IntermediateField.isAlgebraic_iff.1 h)⟩⟩
    have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero hΩ _ hE
    have hle : adjoin F {(t : Ω)} ≤ M := adjoin_simple_le_iff.2 t.2
    have hf : FiniteDimensional (adjoin F {(t : Ω)}) (adjoin (adjoin F {(t : Ω)}) (S0 : Set Ω)) :=
      finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have hle2 : extendScalars hle ≤ adjoin (adjoin F {(t : Ω)}) (S0 : Set Ω) := by
      intro x hx
      have h3 : x ∈ adjoin F (S0 : Set Ω) := hS0 ▸ hML hx
      have h4 : adjoin F (S0 : Set Ω) ≤ (adjoin (adjoin F {(t : Ω)}) (S0 : Set Ω)).restrictScalars F :=
        adjoin_le_iff.2 (subset_adjoin _ _)
      exact h4 h3
    have : FiniteDimensional (adjoin F {(t : Ω)}) (extendScalars hle) :=
      Module.Finite.of_injective (inclusion hle2).toLinearMap (inclusion hle2).injective
    obtain ⟨S, hS⟩ := intermediateField_fg_of_finiteDimensional (extendScalars hle)
    have h5 := congrArg (restrictScalars F) hS
    rw [adjoin_adjoin_left, extendScalars_restrictScalars] at h5
    exact h5 ▸ fg_adjoin_of_finite ((Set.finite_singleton _).union S.finite_toSet)
  · rw [eq_bot_iff]
    intro x hx
    have h2 : inclusion hML x ∈ algebraicClosure F L := (map_mem_algebraicClosure_iff (inclusion hML)).2 hx
    rw [hb] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact mem_bot.2 ⟨c, (inclusion hML).injective (((inclusion hML).commutes c).trans hc)⟩
end
end ProPGrothendieck
