import ForMathlib.NumberField.Prime.Counting
import ForMathlib.NumberField.Discriminant.Different

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

section Relative

variable [Algebra K L]

variable (K L) in
@[fun_prop] theorem hasFiniteSupport_ramificationIdx_sub_one :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1 := by
  refine (HeightOneSpectrum.hasFiniteSupport_differentExponent K L).subset fun w ramified ↦ ?_
  simpa [w.differentExponent_eq_zero_iff, sub_eq_zero] using ramified

variable (K L) in
@[fun_prop] theorem hasFiniteSupport_valueGroupStep_under_sub :
    HasFiniteSupport fun w : Place L ↦ (w.under K).valueGroupStep - w.valueGroupStep := by
  simp only [Place.hasFiniteSupport_iff_comp_finite, Place.valueGroupStep_under, ← sub_one_mul]
  exact (hasFiniteSupport_ramificationIdx_sub_one K L).mul_left _

end Relative

variable (K) in
theorem dvd_discr_iff_exists_ramificationIdx_ne_one {p : ℕ} (hp : p.Prime) : (p : ℤ) ∣ discr K ↔
    ∃ v : HeightOneSpectrum (𝓞 K), v.residueChar = p ∧ v.asIdeal.ramificationIdx ℤ ≠ 1 := by
  have dvd_iff : (p : ℤ) ∣ discr K ↔
      ∃ (P : Ideal (𝓞 K)) (_ : P.IsPrime), (p : 𝓞 K) ∈ P ∧ P.ramificationIdx ℤ ≠ 1 := by
    simpa [Ideal.ramificationIdx_eq_one_iff] using
      (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.1 hp)).not
  simp only [dvd_iff, HeightOneSpectrum.residueChar_eq_iff _ hp]
  exact ⟨fun ⟨P, prime, mem, ramified⟩ ↦
      ⟨⟨P, prime, fun bot ↦ hp.ne_zero (by simpa [bot] using mem)⟩, mem, ramified⟩,
    fun ⟨v, mem, ramified⟩ ↦ ⟨v.asIdeal, v.isPrime, mem, ramified⟩⟩

variable (K) in
def IsUnramifiedOutside (N : ℕ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ N

variable {N : ℕ}

theorem isUnramifiedOutside_iff : IsUnramifiedOutside K N ↔
    ∀ v : HeightOneSpectrum (𝓞 K), ¬v.residueChar ∣ N → v.asIdeal.ramificationIdx ℤ = 1 := by
  constructor
  · refine fun h v ↦ not_imp_comm.1 fun ramified ↦ h _ v.residueChar_prime ?_
    exact (dvd_discr_iff_exists_ramificationIdx_ne_one K v.residueChar_prime).2 ⟨v, rfl, ramified⟩
  · intro h p hp dvd
    obtain ⟨v, rfl, ramified⟩ := (dvd_discr_iff_exists_ramificationIdx_ne_one K hp).1 dvd
    exact not_imp_comm.1 (h v) ramified

theorem differentExponent_le_ramificationIdx_int_mul (v : HeightOneSpectrum (𝓞 K)) :
    v.differentExponent ℚ ≤
      v.asIdeal.ramificationIdx ℤ * (1 + Nat.log v.residueChar (finrank ℚ K)) := by
  have hensel := v.differentExponent_lt_add_ord_lcmUpto (K := ℚ)
  rw [v.ramificationIdx_ringOfIntegers_rat, v.ord_natCast,
    Nat.factorization_lcmUpto _ v.residueChar_prime] at hensel
  linarith

end NumberField
