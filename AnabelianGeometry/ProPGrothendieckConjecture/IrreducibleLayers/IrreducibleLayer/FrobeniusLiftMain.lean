import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.FrobeniusLift

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Polynomial
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap gaussPoints_holds gaussPoint_valuation_algebraMap_lt_one_iff)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
theorem exists_adjoin_simple_eq_adjoin_finset {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (A : Finset Ω) : ∃ z, K⟮z⟯ = adjoin K (A : Set Ω) := by
  have := finiteDimensional_adjoin (K := K) (S := (A : Set Ω)) fun y _ => Algebra.IsIntegral.isIntegral y
  obtain ⟨z, hz⟩ := Field.exists_primitive_element K (adjoin K (A : Set Ω))
  exact ⟨z, by rw [← lift_adjoin_simple, hz, lift_top]⟩
theorem exists_maximal_integralClosure_of_valuation {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (d : Algebra.trdeg k Ω = 1) {W : ValuationSubring Ω} (pl : IsPlaceTrivialOnConstants k W) {A : Set Ω} (h : A ⊆ W) :
    ∃ m : Ideal (integralClosure (Algebra.adjoin k A) Ω), m.IsMaximal ∧ ∀ y, y.1 ∈ W ∧ (W.valuation y.1 < 1 → y ∈ m) := by
  have kP : ∀ a, algebraMap k Ω a ∈ W := fun a => pl.2 _ (isAlgebraic_algebraMap a)
  have a : ∀ y : integralClosure (Algebra.adjoin k A) Ω, y.1 ∈ W := fun ⟨y, g, m, e⟩ => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral W y from isIntegral_subring_of_monic_coeff_mem W.toSubring (m.map (algebraMap _ Ω)) (by rw [eval_map]; exact e) fun n => by
      rw [coeff_map]; exact Algebra.adjoin_le (S := ⟨W.toSubring.toSubsemiring, kP⟩) h (g.coeff n).2)
    exact w.2
  let f := (IsLocalRing.residue W).comp ((integralClosure (Algebra.adjoin k A) Ω).val.toRingHom.codRestrict W a)
  refine ⟨_, RingHom.ker_isMaximal_of_surjective f (IsLocalRing.residue_surjective.forall.2 fun y => ?_), fun y => ⟨a y, fun u => (IsLocalRing.residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 u)⟩⟩
  obtain ⟨c, e⟩ : ∃ c, W.valuation (y - algebraMap k Ω c) < 1 := by
    by_cases t : IsAlgebraic k y.1
    · obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k y.1 (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible t.isIntegral))
      exact ⟨c, by simp [e]⟩
    by_contra! n
    refine pl.1 (top_unique fun w _ => ?_)
    obtain ⟨c, e⟩ := rc_l1 ((trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self k _) t).2.1 w)
    exact e W y.2 fun a _ => ⟨kP a, ((W.valuation_le_one_iff _).2 (sub_mem y.2 (kP a))).antisymm (n a)⟩
  refine ⟨algebraMap k _ c, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((IsLocalRing.residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 e)))).symm⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
