import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.PrimeOfEmbedding
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.WeightExistence
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.PowerMap

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Cardinal NumberField
theorem exists_padicUnits_hom_ker_isOfFinOrder (p : ℕ) [Fact p.Prime] : ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u := by
  obtain ⟨lg, l⟩ := (padic_log_existence p).1
  obtain ⟨f, c, e⟩ := NumberFieldCase₂.exists_continuous_log_hom_padicInt_units l
  refine ⟨f, c, fun u => ⟨fun o => ?_, fun o => (f.isOfFinOrder o).eq_one'⟩⟩
  have := (((padic_log_existence p).2 lg l).2.1 _ ((NumberFieldCase₂.norm_padicIntToPadicComplex₃ _).trans (PadicInt.norm_units u))).1 (by rw [← e, o, toAdd_one, map_zero])
  exact (Function.Injective.isOfFinOrder_iff (f := (NumberFieldCase₂.padicIntToPadicComplex₆ p).toMonoidHom.comp (Units.coeHom _)) (NumberFieldCase₂.isometry_padicIntToPadicComplex.injective.comp Units.val_injective)).1 this
theorem hp_loc (p : ℕ) [Fact p.Prime] {A : Type} [Field A] [CharZero A] [IsAlgClosure ℚ A] (w : Ideal (𝓞 A)) (m : w.IsMaximal) (o : (p : 𝓞 A) ∈ w) (u : A ≃ₐ[ℚ] A) (h : u ∈ w.inertia (A ≃ₐ[ℚ] A)) :
    ∃ (ι : A →+* PadicAlgCl p) (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), (∀ z, ι (u z) = τ (ι z)) ∧ ∀ y, ‖y‖ ≤ 1 → ‖τ y - y‖ < 1 := by
  obtain ⟨ι, rfl⟩ := exists_primeOfEmbedding_eq p w o
  obtain ⟨τ, e⟩ := exists_galois_lift_of_primeOfEmbedding_eq p ι u.toRingEquiv (by
    ext x
    have t : u • x - x ∈ jsW p ι := h x
    change x ∈ jsW p ι ↔ u • x ∈ jsW p ι
    exact ⟨fun v => by simpa using add_mem t v, fun v => by simpa using sub_mem v t⟩)
  have n : ∀ y, ‖τ y‖ = ‖y‖ := fun y => (spectralNorm_eq_of_equiv τ y).symm
  have U := IsUltrametricDist.norm_add_le_max (S := PadicAlgCl p)
  have I : ∀ a, IsIntegral ℤ a → ‖τ (ι a) - ι a‖ < 1 := fun a i => by
    have t : ‖ι (u a - a)‖ < 1 := h ⟨a, i⟩
    rwa [map_sub, show ι (u a) = _ from e a] at t
  have G : ∀ z s, ‖ι z‖ ≤ 1 → IsIntegral ℤ s → IsIntegral ℤ (z * s) → ¬ ‖ι s‖ < 1 → ‖τ (ι z) - ι z‖ < 1 := fun z s a b c d => by
    refine (le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 d)).trans_lt ?_
    rw [← norm_mul, show (τ (ι z) - ι z) * ι s = (τ (ι (z * s)) - ι (z * s)) + -(τ (ι z) * (τ (ι s) - ι s)) by simp only [map_mul]; ring]
    refine (U _ _).trans_lt (max_lt (I _ c) ?_)
    rw [norm_neg, norm_mul, n]
    exact mul_lt_one_of_nonneg_of_lt_one_right a (norm_nonneg _) (I s b)
  refine ⟨ι, τ, e, fun y q => ?_⟩
  obtain ⟨b, ba, bn⟩ := HyperbolicCurves.exists_isAlgebraic_norm_sub_lt₄ y one_pos
  have := IsAlgClosure.isAlgClosed ℚ (K := A)
  obtain ⟨z, rfl⟩ : ∃ z, ι z = b := by
    let _ := ι.toAlgebra
    exact minpoly.mem_range_of_degree_eq_one A b (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible (ba.tower_top A).isIntegral))
  have zo : ‖ι z‖ ≤ 1 := by
    rw [show ι z = y + -(y - ι z) by ring]
    exact (U _ _).trans (max_le q (by rw [norm_neg]; exact bn.le))
  have zi : ‖τ (ι z) - ι z‖ < 1 := by
    obtain ⟨a, s, ha, hs, hn, k | k⟩ := exists_isIntegral_mul_eq_of_isAlgebraic_embedding p ι (IsAlgClosure.isAlgebraic.isAlgebraic z)
    · refine G z a zo ha (k ▸ hs) fun t => hn ?_
      rw [← k, map_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right zo (norm_nonneg _) t
    · exact G z s zo hs (k ▸ ha) hn
  rw [show τ y - y = τ (y - ι z) + ((τ (ι z) - ι z) + -(y - ι z)) by rw [map_sub]; ring]
  exact (U _ _).trans_lt (max_lt ((n _).trans_lt bn) ((U _ _).trans_lt (max_lt zi (by rwa [norm_neg]))))
theorem hp_ext {A I Ω C : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] [Field Ω] [CharZero Ω] [Algebra A Ω] [Field C] [CharZero C] [IsAlgClosed C] {u : I → Ω} (b : IsTranscendenceBasis ℚ u) {v : I → C} (i : AlgebraicIndependent ℚ v)
    (e : A →+* C) : ∃ ι : Ω →+* C, (∀ z, ι (algebraMap A Ω z) = e z) ∧ ∀ t, ι (u t) = v t := by
  let _ := e.toAlgebra
  have hu := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ A).1 b
  have hv := i.extendScalars A
  let j : Algebra.adjoin A (Set.range u) →ₐ[A] C := (MvPolynomial.aeval v).comp hu.1.aevalEquiv.symm.toAlgHom
  let _ := j.toRingHom.toAlgebra
  have : FaithfulSMul (Algebra.adjoin A (Set.range u)) C := (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ h => hu.1.aevalEquiv.symm.injective (hv h)
  have := hu.isAlgebraic
  let θ : Ω →ₐ[Algebra.adjoin A (Set.range u)] C := IsAlgClosed.lift
  refine ⟨θ, fun z => (θ.commutes (algebraMap _ _ z)).trans (j.commutes z), fun t => ?_⟩
  have := θ.commutes (hu.1.aevalEquiv (.X t))
  rw [hu.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X] at this
  exact this.trans ((congrArg (MvPolynomial.aeval v) (hu.1.aevalEquiv.symm_apply_apply _)).trans (MvPolynomial.aeval_X _ _))
end ProPGrothendieck.IR.SingleIrreducibleLayer
