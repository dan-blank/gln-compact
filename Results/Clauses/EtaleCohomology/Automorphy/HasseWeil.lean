import Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry Polynomial Matrix Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Etale

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} {b : ℕ → ℕ} {P : ℕ → HeightOneSpectrum (𝓞 k) → Polynomial ℤ}
  {ℓ i r : ℕ} [prime : Fact ℓ.Prime] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem nonempty_equiv_of (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] : Nonempty (Ω ≃ₐ[F] AlgebraicClosure F) :=
  ⟨IsAlgClosure.equiv F _ _⟩

variable (k) in
omit [NumberField k] in
theorem nonempty_equiv : Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) :=
  @nonempty_equiv_of k CharactersWithLocalConditions.Qb _ _ _ (isAlgClosure k)

theorem roots_rat (e : ℚ →+* ℂ) (Q : Polynomial ℤ) : ((Q.map (Int.castRingHom ℚ)).map e).roots = Q.aroots ℂ := by
  rw [Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]

theorem IsWeilSystem.hypotheses (h : IsWeilSystem d f b P) (coh : IsCohomology f i ρ) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 k)), Continuous (ρ.comp c.autCongr.symm.toMonoidHom) ∧
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure k)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure k/k), ρ.comp c.autCongr.symm.toMonoidHom σ = 1) ∧
        ∀ σ : Gal(AlgebraicClosure k/k), (∀ x : 𝓞 (AlgebraicClosure k), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
          (ρ.comp c.autCongr.symm.toMonoidHom σ⁻¹).val.charpoly = ((P i 𝔭).map (Int.castRingHom ℚ)).map (algebraMap ℚ (PadicAlgCl ℓ))) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ (((P i 𝔭).map (Int.castRingHom ℚ)).coeff n)) ∧
      ∀ 𝔭 ∉ S, ∀ e : ℚ →+* ℂ, ∀ α ∈ (((P i 𝔭).map (Int.castRingHom ℚ)).map e).roots,
        ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((i : ℝ) / 2) := by
  obtain ⟨-, cont, has⟩ := h.independent ℓ i r ρ coh
  have fin := Filter.eventually_cofinite.1 (h.good.and (GoodReductionPurity.eventually_away k prime.out.ne_zero))
  have good (𝔭) (out : 𝔭 ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  refine ⟨fin.toFinset, cont.comp (continuous_autCongr_symm c), fun 𝔭 out 𝔓 max lies => ?_, fun 𝔭 _ n => ?_,
    fun 𝔭 out e α root => h.pure i 𝔭 (good 𝔭 out).1 α (roots_rat e _ ▸ root)⟩
  · refine ((has 𝔭 (good 𝔭 out).1 (good 𝔭 out).2).autCongr c 𝔓 max lies).imp_right fun frob σ hσ => (frob σ hσ).trans ?_
    rw [Polynomial.map_map]
    exact congrArg (Polynomial.map · (P i 𝔭)) (RingHom.ext_int _ _)
  · rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap (R := ℤ)

end MainClauses.ArithmeticGeometry.Etale
