import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Descent
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Local (sm)
open Automorphic (IsChar)

namespace Quad
variable {k : Type} [Field k] [NumberField k]

theorem recip {p ℓ : ℕ} (hp : p % 2 = 1) (h : ℓ % 4 = 3) : jacobiSym p ℓ = jacobiSym (-ℓ) p := by
  rw [jacobiSym.neg _ (Nat.odd_iff.2 hp)]
  obtain h1 | h3 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.2 (by omega))]
  · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul, jacobiSym.quadratic_reciprocity_three_mod_four h3 h]

theorem euler {p : ℕ} (pp : p.Prime) (hp : p % 2 = 1) (a : ℤ) (f : ℕ) : (p : ℤ) ∣ a ^ (p ^ f / 2) - jacobiSym a p ^ f := by
  have := Fact.mk pp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← jacobiSym.legendreSym.to_jacobiSym]
  push_cast
  rw [sub_eq_zero, legendreSym.eq_pow]
  induction f with
  | zero => simp
  | succ f ih =>
    obtain ⟨x, hx⟩ := (Nat.odd_iff.2 hp).pow (n := f)
    have e : p ^ (f + 1) / 2 = p ^ f / 2 * p + p / 2 := by
      rw [pow_succ, hx, show (2 * x + 1) / 2 = x by omega, add_mul, mul_assoc]; omega
    rw [e, pow_add, pow_mul, ZMod.pow_card, ih, pow_succ]

theorem above (p : Nat.Primes) : (∃ T : Finset (Pl k), {v : Pl k | ((p : ℕ) : 𝓞 k) ∈ v.asIdeal} = T) ∧
    ∀ v : Pl k, ((p : ℕ) : 𝓞 k) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = (p : ℕ) ^ primeDegreeK v ∧ ∀ a : ℤ, (a : 𝓞 k) ∈ v.asIdeal → ((p : ℕ) : ℤ) ∣ a := by
  refine ⟨(number_field_places_third_quadratic_statement k p (by exact_mod_cast p.2.ne_zero)).imp fun T h => Set.ext fun v => (h.1 v).symm, fun v hv => ⟨?_, fun a ha => ?_⟩⟩
  · obtain ⟨e, he⟩ := rational_places_aux_one
    have := ((numberFieldPlaces_aux_holds ℚ k).2.2 v).2
    rw [((degs k).mem p _ (((he p).2 p).1.2 dvd_rfl) v).1 hv, q, q, (he p).1, ← ((degs k).deg v).1] at this
    exact_mod_cast this
  · by_contra h
    obtain ⟨x, y, e⟩ := (Nat.prime_iff_prime_int.1 p.2).irreducible.coprime_iff_not_dvd.2 h
    refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : (1 : 𝓞 k) = x * (p : ℕ) + y * a := by exact_mod_cast congrArg (Int.cast (R := 𝓞 k)) e.symm
    exact this ▸ add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ ha)

theorem leg_int (p : Nat.Primes) (hp : (p : ℕ) % 2 = 1) {a : ℤ} (ha : ¬((p : ℕ) : ℤ) ∣ 2 * a) (j : jacobiSym a p = 1 ∨ jacobiSym a p = -1) (v : Pl k)
    (hv : ((p : ℕ) : 𝓞 k) ∈ v.asIdeal) : leg (a : 𝓞 k) v = (jacobiSym a p : ℂ) ^ primeDegreeK v := by
  obtain ⟨n, d⟩ := (above p).2 v hv
  have h2 : ¬((p : ℕ) : ℤ) ∣ 2 := fun h => ha (h.mul_right _)
  obtain ⟨e, he, l, m⟩ := ((number_field_places_legendre_statement k v).2.2 fun h => h2 (d 2 (by simpa using h))).2.2 a fun h => ha ((d a h).mul_left _)
  have := dvd_sub (euler p.2 hp a (primeDegreeK v)) (d (a ^ ((p : ℕ) ^ primeDegreeK v / 2) - e) (by simpa [n] using m))
  rw [sub_sub_sub_cancel_left] at this
  have j' : jacobiSym a p ^ primeDegreeK v = 1 ∨ jacobiSym a p ^ primeDegreeK v = -1 := by
    obtain j | j := j <;> simp [j, neg_one_pow_eq_or]
  rw [l, ← Int.cast_pow]
  obtain rfl | rfl := he <;> obtain j | j := j' <;> rw [j] at this ⊢
  · exact absurd this h2
  · exact absurd (dvd_neg.1 this) h2

end Quad
open Quad

end GeneralLinearForms.Converse
