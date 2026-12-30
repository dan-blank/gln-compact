import AbelianVarieties.ThetaFunctions.Assembly.All

namespace ThetaHeight

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module ThetaUniformization ThetaUniformization.UniformizationLemmas IntermediateField

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L]

open ArithmeticLemmas in
theorem exists_torsionField {C : Type} [AddCommGroup C] (w : Gal K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset Qb, ∀ γ : Gal K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : Fld) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : Gal K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ Qb := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb
  obtain ⟨G, -, h2, h3, h4⟩ := fix_quot w hf hc
  have h1 : IsOpenIn G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (toAlg K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixing_fixed h1,
      Subgroup.index_map_of_injective _ (toAlg_injective K), toAlg_range, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (toAlg K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (toAlg K γ)).symm.trans ?_
  rw [fixing_fixed h1, Subgroup.mem_map_iff_mem (toAlg_injective K)]

theorem exists_rootField {ζ : Qb} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : Fld) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : Gal K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : Qb →+* Qb).eqLocusField (RingHom.id Qb)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

end ThetaHeight
