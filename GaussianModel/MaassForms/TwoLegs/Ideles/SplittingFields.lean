import GaussianModel.MaassForms.TwoLegs.Ideles.AdeleDecomposition
import GaussianModel.MaassForms.TwoLegs.Ideles.Action
import GaussianModel.MaassForms.TwoLegs.Covers.Defs

noncomputable section
namespace Maass.Legs.AutomorphicFormDictionary
open GaussianFoundations Line Adelic NumberField NumberField.mixedEmbedding Matrix Filter Topology
open GaussianFoundations.Ideles (Place Idele Adele arch withArch pnorm inorm)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] (D : AutomorphicFormDictionary Q F)
variable {p : ℕ}

theorem exists_field (h : Q.tr ^ 2 < 4 * Q.nm) : ∃ (F : Type) (_ : Field F) (_ : NumberField F), Nonempty (AutomorphicFormDictionary Q F) := by
  have : Fact (∀ r : ℚ, r ^ 2 ≠ -Q.nm + Q.tr * r) := ⟨fun r e => by
    have : (Q.tr : ℚ) ^ 2 < 4 * Q.nm := mod_cast h
    nlinarith [sq_nonneg (2 * r - Q.tr)]⟩
  let F := QuadraticAlgebra ℚ (-Q.nm) Q.tr
  have d (_ : Module ℚ F) : Module.finrank ℚ F = 2 := by convert QuadraticAlgebra.finrank_eq_two (R := ℚ) (-Q.nm) Q.tr; exact Subsingleton.elim ..
  have : NumberField F := { to_finiteDimensional := @FiniteDimensional.of_finrank_eq_succ _ _ _ _ (_) _ (d _) }
  exact ⟨F, inferInstance, this, ⟨QuadraticAlgebra.omega, by ext <;> simp [sq, F], d _, h⟩⟩

include D in
theorem splits (P : p.Prime) (h : SplitsAt Q p) : Splits F p := by
  let z : 𝓞 F := ⟨D.z, D.isIntegral_z⟩
  have key {r s : ℤ} (n : (r : ZMod p) ≠ s) (a : (r + s : ZMod p) = Q.tr) (b : (r * s : ZMod p) = Q.nm) :
      ∃ v : Place F, (p : 𝓞 F) ∈ v.asIdeal ∧ z - r ∈ v.asIdeal := by
    obtain ⟨I, m, l⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F), z - r}) fun e => by
      obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      obtain ⟨i, c⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r + s) Q.tr p).1 (mod_cast a)
      obtain ⟨j, d⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r * s) Q.nm p).1 (mod_cast b)
      have p0 := P.ne_zero
      have : D.num ![-s / p, -1 / p] = (x * (z - s) + y * (i * z - j) : 𝓞 F) := by
        have e := congrArg (algebraMap _ F) e
        have c := congrArg (Int.cast : ℤ → F) c
        have d := congrArg (Int.cast : ℤ → F) d
        simp only [map_add, map_mul, map_sub, map_intCast, map_natCast, map_one, show algebraMap _ F z = D.z from rfl, num_apply, cons_val] at e ⊢
        push_cast at c d ⊢; field_simp
        linear_combination (s - D.z) * e + algebraMap _ F y * (D.root + D.z * c - d)
      obtain ⟨k, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (D.isIntegral_trace ((congrArg _ this).mpr (RingOfIntegers.isIntegral_coe _))).1
      have : k * p = Q.tr - 2 * s := by qify; rw [← eq_intCast (algebraMap ℤ ℚ), e]; simp; field_simp; ring
      have := congrArg (Int.cast : ℤ → ZMod p) this
      simp at this
      exact n (by linear_combination a - this)
    obtain ⟨l, k⟩ := Set.pair_subset_iff.1 (Ideal.span_le.1 l)
    exact ⟨⟨I, m.isPrime, by rintro rfl; simp [P.ne_zero] at l⟩, l, k⟩
  obtain ⟨r, s, n, a, b⟩ := ZMod.intCast_surjective.exists₂.1 h
  obtain ⟨v, m, i⟩ := key n a b
  obtain ⟨w, k, j⟩ := key n.symm (by rwa [add_comm]) (by rwa [mul_comm])
  have ne : v ≠ w := by
    rintro rfl
    obtain ⟨x, y, e⟩ := ((Nat.prime_iff_prime_int.1 P).coprime_iff_not_dvd.2 (mt (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 n)).intCast (R := 𝓞 F)
    exact v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ (by simpa)) (Ideal.mul_mem_left _ _ (by simpa using sub_mem i j)))
  have d : pnorm v * pnorm w ∣ p ^ 2 := by
    have := map_dvd Ideal.absNorm ((v.isCoprime_of_ne w ne).mul_dvd (Ideal.dvd_span_singleton.2 m) (Ideal.dvd_span_singleton.2 k))
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, RingOfIntegers.rank, D.finrank] at this
    simpa [Int.natAbs_pow] using this
  obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow P).1 (dvd_of_mul_right_dvd d)
  obtain ⟨j, -, f⟩ := (Nat.dvd_prime_pow P).1 (dvd_of_mul_left_dvd d)
  rw [e, f, ← pow_add, Nat.pow_dvd_pow_iff_le_right P.one_lt] at d
  have : i ≠ 0 := by rintro rfl; exact (Ideles.one_lt_pnorm v).ne' e
  have : j ≠ 0 := by rintro rfl; exact (Ideles.one_lt_pnorm w).ne' f
  exact ⟨v, w, ne, by rw [e, show i = 1 by omega, pow_one], by rw [f, show j = 1 by omega, pow_one]⟩

variable (Q)

end Maass.Legs.AutomorphicFormDictionary
