import Reciprocity.FontaineMazur.Comparison.DeRham.Reformulation

open NumberField IsDedekindDomain Polynomial Matrix Filter
open FontaineMazurTheory.Checks.ArtinExamples (ramified)
open FontaineMazurTheory.Checks.TateTwistExamples (chi chi_frob exists_frob frob_iff NoSubspace Hypotheses)
open scoped FontaineMazurTheory.Checks.TateTwistExamples

noncomputable section

namespace FontaineMazurTheory.Checks.DeRhamExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [Field F] [NumberField F] {r : ℕ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem exists_cyclotomic_period (e : AlgebraicClosure F →+* PadicAlgCl ℓ) :
    ∃ t : PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]), Irreducible t ∧ ∀ g : (localField e).fixingSubgroup,
      action g.1 (PeriodRingTheory.toB ℓ _ t) =
        algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) (chi F ℓ (restrict e g)).val * PeriodRingTheory.toB ℓ _ t := by
  obtain ⟨ε, t, hε, hprim, -, hlog, hfil⟩ :=
    PeriodRingTheory.exists_eps (p := ℓ) (R := PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])
  refine ⟨t, PeriodRingTheory.irreducible_of_fil hfil, fun g => ?_⟩
  rw [action_apply, PeriodRingTheory.act_toB,
    PeriodRingTheory.deRhamPlusAction_cyclotomicPeriod (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]) hε hlog g.1 (chi F ℓ (restrict e g)).val, map_mul]
  · rfl
  intro n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ((PeriodRingTheory.toC ℤ_[ℓ] ℚ_[ℓ]).comp e).injective).eq_pow_of_pow_eq_one
    (hprim n).pow_eq_one
  rw [← hi, ← map_pow, ← map_pow, RingHom.comp_apply, PeriodRingTheory.smul_toCompletion, ← restrict_spec]
  exact congrArg ((PeriodRingTheory.toC ℤ_[ℓ] ℚ_[ℓ]).comp e) (cyclotomicCharacter.spec ℓ (restrict e g).toRingEquiv _
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]))

theorem isDeRham_twist (h : IsDeRham ρ) (k : ℤ) : IsDeRham (twist ρ k) := by
  refine (isDeRham_iff _).2 fun e => ?_
  obtain ⟨t, ht, hg⟩ := exists_cyclotomic_period e
  have := Spanned.twist (B := DeRhamPeriods ℓ) ((isDeRham_iff _).1 h e)
    (IsFractionRing.to_map_eq_zero_iff.not.2 ht.ne_zero) hg k
  have h2 : localRep e (twist ρ k) = fun g => ((chi F ℓ (restrict e g)).val : ℚ_[ℓ]) ^ k • localRep e ρ g :=
    funext fun g => LinearMap.ext fun v => by
      simp only [localRep, twist_val, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
        mulVecLin_apply, Matrix.smul_mulVec]
  rw [DeRhamAt, h2]
  exact this

theorem Geometric.twist (h : Geometric ρ) (k : ℤ) : Geometric (twist ρ k) :=
  (geometric_iff _).2 ⟨continuous_twist h.1 k,
    (finite_ramified_iff _).2 ((h.2.1.and (eventually_notMem ℓ F)).mono fun _ h => h.1.twist h.2 k),
    isDeRham_twist ((geometric_iff _).1 h).2.2 k⟩

theorem geometric_artin (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K]
    [IsGalois F K] (ρ₀ : Gal(K/F) →* GL (Fin r) (PadicAlgCl ℓ)) :
    Geometric (ρ₀.comp (AlgEquiv.restrictNormalHom K)) := by
  obtain ⟨h1, h2, -⟩ := ArtinExamples.artin K ρ₀ _ rfl
  refine (geometric_iff _).2 ⟨h1, h2, (isDeRham_iff _).2 fun e => ?_⟩
  refine spanned_of_finite (B := DeRhamPeriods ℓ) (F := F) (embedding.comp (e.comp (algebraMap K _)))
    (fun s v => (ρ₀ s).val *ᵥ v) (by simp) fun g =>
    ⟨AlgEquiv.restrictNormalHom K (restrict e g), fun x => ?_, fun u v => by simp [localRep]⟩
  simp only [RingHom.comp_apply]
  rw [action_embedding, ← restrict_spec]
  exact congrArg (embedding.comp e) (AlgEquiv.restrictNormal_commutes _ K x).symm

theorem twist_twist_neg (k : ℤ) : twist (twist ρ k) (-k) = ρ :=
  MonoidHom.ext fun σ => Units.ext <| by
    rw [twist_val, twist_val, _root_.zpow_neg,
      inv_smul_smul₀ (zpow_ne_zero _ (PadicInt.coe_ne_zero.2 (chi F ℓ σ).ne_zero))]

scoped instance instInfiniteHeightOneSpectrumRingOfIntegers : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have : Infinite (HeightOneSpectrum ℤ) := Rat.HeightOneSpectrum.primesEquiv.infinite_iff.2 inferInstance
  choose P h1 h2 using fun p : HeightOneSpectrum ℤ =>
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p.asIdeal
  refine .of_injective (fun p => ⟨P p, (h1 p).isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩)
    fun p q h => HeightOneSpectrum.ext ?_
  rw [(h2 p).over, (h2 q).over]
  exact congrArg (·.asIdeal.under ℤ) h

end FontaineMazurTheory.Checks.DeRhamExamples
