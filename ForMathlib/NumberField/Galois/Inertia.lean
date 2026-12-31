import ForMathlib.Compatibility02.Zeta
import ForMathlib.NumberField.Discriminant.Different
import ForMathlib.Derivation.Unramified
import ForMathlib.LinearAlgebra.BaseChange.Basic
import ForMathlib.CommutativeAlgebra.Etale.Coordinates
import ForMathlib.PowerSeries.Adic
import ForMathlib.Valuation.Discrete.Order
import ForMathlib.CommutativeAlgebra.IntegralExtension.Basic
later_mathlib

open Module Function IsDedekindDomain NumberField

theorem Ideal.pow_smul_sub_pow_mem {M R : Type*} [Monoid M] [CommRing R]
    [MulAction M R] {I : Ideal R}
    {σ : M} {n : ℕ} (acts : ∀ x, σ • x - x ^ n ∈ I) (i : ℕ)
    (x : R) : σ ^ i • x - x ^ n ^ i ∈ I := by
  simp only [← Ideal.Quotient.eq] at acts ⊢
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_smul, acts, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]

open RingOfIntegers in
theorem NumberField.ringHom_eq_of_not_dvd_discr {K C k : Type*} [Field K] [NumberField K] [Field C]
    [CharZero C] [CommRing k] {p : ℕ} [CharP k p] (ρ : 𝓞 C →+* k)
    (not_dvd : ¬ (p : ℤ) ∣ discr K) {ι ι' : K →+* C}
    (congruent : ∀ a, ρ (mapRingHom ι a) = ρ (mapRingHom ι' a)) : ι = ι' := by
  classical
  contrapose! not_dvd with distinct
  obtain ⟨γ, closed⟩ := exists_sum_mul_eq_ite (basis K) (AlgebraicClosure C)
  have diagonal (σ : K →+* C) : ∑ i, σ (basis K i) * ι (γ i) = if σ = ι then (discr K : C) else 0 :=
    let e := algebraMap C (AlgebraicClosure C)
    e.injective (by simpa [RingHom.cancel_left e.injective, apply_ite e] using closed (e.comp σ) (e.comp ι))
  have discr_eq : (discr K : 𝓞 C) =
      ∑ i, (mapRingHom ι (basis K i) - mapRingHom ι' (basis K i)) * mapRingHom ι (γ i) := by
    ext
    simp [sub_mul, diagonal, distinct.symm]
  exact (CharP.intCast_eq_zero_iff k p _).1 (by simpa [congruent] using congr(ρ $discr_eq))
