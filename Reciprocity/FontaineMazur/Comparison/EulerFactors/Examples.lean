import Reciprocity.FontaineMazur.Comparison.EulerFactors.Frobenius
import Reciprocity.FontaineMazur.Comparison.Ramification.Examples

open NumberField IsDedekindDomain Polynomial Matrix

namespace FontaineMazurTheory.Checks.TateTwistExamples

section Hypotheses

variable (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

noncomputable def chi : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure F) ℓ).comp (MulSemiringAction.toRingAut _ _)

noncomputable def tate (k : ℕ) : Gal(AlgebraicClosure F/F) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Units.map (ArtinExamples.toMatrix ℓ).toMonoidHom).comp (chi F ℓ ^ k)⁻¹

variable {F ℓ} in
theorem chi_frob {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal)
    {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} [h𝔓 : 𝔓.IsPrime] [hover : 𝔓.LiesOver 𝔭.asIdeal]
    {σ : Gal(AlgebraicClosure F/F)} (hσ : IsArithFrobAt (𝓞 F) σ 𝔓) :
    (chi F ℓ σ).val = Ideal.absNorm 𝔭.asIdeal := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  change PadicInt.toZModPow n (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv).val = _
  rw [cyclotomicCharacter.toZModPow, map_natCast]
  refine (modularCyclotomicCharacter.unique _ _ σ.toRingEquiv fun t ht => ?_).symm
  have ht' := (mem_rootsOfUnity' _ _).1 ht
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ ht']
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 (AlgebraicClosure F), (x : AlgebraicClosure F) = t :=
    ⟨⟨t, IsIntegral.of_pow (pow_pos hℓ.out.pos n) (ht' ▸ isIntegral_one)⟩, rfl⟩
  rw [← hx] at ht' ⊢
  have := hσ.apply_of_pow_eq_one (ζ := x) (m := ℓ ^ n) (RingOfIntegers.ext (by simpa using ht'))
    fun h => h𝔭 (by
      rw [Nat.cast_pow] at h
      simpa [hover.over] using h𝔓.mem_of_pow_mem _ h)
  rw [← hover.over] at this
  exact congrArg (fun z : 𝓞 (AlgebraicClosure F) => (z : AlgebraicClosure F)) this

end Hypotheses

end FontaineMazurTheory.Checks.TateTwistExamples
