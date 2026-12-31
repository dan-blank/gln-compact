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

include Q in
theorem norm_ratCast (q : ℚ) : ‖(q : E)‖ = ‖(q : ℚ_[ℓ])‖ := by
  simpa only [Rat.cast_zero, mul_zero, sub_zero, norm_zero, max_eq_left (_root_.norm_nonneg _)] using Q.norm_eq q 0

theorem exists_larger (P : p.Prime) (im : Q.tr ^ 2 < 4 * Q.nm) (sp : SplitsAt Q p) (g : ¬Generates Q) :
    ∃ Q' : Quadratic ℓ E, SplitsAt Q' p ∧ ∃ k : ℕ, 1 < k ∧ 4 * Q.nm - Q.tr ^ 2 = k ^ 2 * (4 * Q'.nm - Q'.tr ^ 2) := by
  have := Fact.mk P
  have : CharZero E := charZero_of_inj_zero fun n h => by simpa [h, eq_comm] using norm_ratCast Q n
  obtain ⟨F, _, _, ⟨D⟩⟩ := exists_field im
  simp only [Generates, not_forall] at g
  obtain ⟨a, b, m, n, s, t, g⟩ := g
  have int {q : ℚ} (h : IsIntegral ℤ (q : F)) : ∃ j : ℤ, j = q := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff (B := F).1 (by rwa [eq_ratCast]))
  have x : IsIntegral ℤ (a - D.z * b) := open Polynomial in ⟨X ^ 2 - C m * X + C n, by monicity!, by
    have s := congrArg (Rat.cast : ℚ → F) s
    have t := congrArg (Rat.cast : ℚ → F) t
    push_cast at s t; simp [-eq_intCast]; linear_combination (a - D.z * b) * s - t + (b : F) ^ 2 * D.root⟩
  have one : b.den ≠ 1 := fun h => by
    lift b to ℤ using h
    obtain ⟨j, e⟩ := int (q := a) (by convert x.add (D.isIntegral_z.zsmul b) using 1; simp; ring)
    exact g ⟨j, b, e.symm, rfl⟩
  have pos := b.den_nz
  obtain ⟨u, v, e⟩ := b.isCoprime_num_den
  have y : IsIntegral ℤ (u * a - D.z / b.den) := by
    have e := congrArg (Int.cast : ℤ → F) e
    convert (x.zsmul u).sub (D.isIntegral_z.zsmul v) using 1
    push_cast at e; simp only [zsmul_eq_mul, Rat.cast_def b]; field_simp; linear_combination D.z * e
  generalize b.den = k at one pos y
  obtain ⟨j, e⟩ := int (q := k * u * a) (by convert (y.nsmul k).add D.isIntegral_z using 1; simp; field_simp; ring)
  obtain ⟨⟨T, s⟩, N, t⟩ := (D.isIntegral_trace (a := ![j / k, 1 / k]) (by convert y using 1; simp [num_apply, e]; field_simp)).imp
    IsIntegrallyClosed.isIntegral_iff.1 IsIntegrallyClosed.isIntegral_iff.1
  have unit : ‖(k : ℚ_[ℓ])‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ k).antisymm <| by
    have := Padic.norm_int_le_one (p := ℓ) N
    rw [← Rat.cast_intCast, ← eq_intCast (algebraMap ℤ ℚ), t, norm_det, sq_le_one_iff₀ (by positivity), max_le_iff] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (mod_cast pos))).1 (by simpa using this.2)
  have s : Q.tr = 2 * j - k * T := by qify; rw [← eq_intCast (algebraMap ℤ ℚ) T, s]; simp; field_simp; ring
  have t : Q.nm = k ^ 2 * N - j * k * T + j ^ 2 := by qify; rw [← eq_intCast (algebraMap ℤ ℚ) N, t]; simp [det_times, s]; field_simp; ring
  refine ⟨⟨(j - Q.z) / k, T, N, ?_, fun a b => ?_⟩, ?_, k, by omega, by simp only [s, t]; ring⟩
  · have := Q.root
    rw [s, t] at this; push_cast at this; field_simp; linear_combination this
  · have := Q.norm_eq (a + j * (-b / k)) (-b / k)
    push_cast at this
    rw [max_norm_add, norm_div, unit, div_one, norm_neg] at this
    rw [← this]; congr 1; ring
  · obtain ⟨x, y, n, a, b⟩ := sp
    rw [s] at a; rw [t] at b; push_cast at a b
    have : (k : ZMod p) ≠ 0 := fun h => n (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h] at a b; linear_combination (x + y + 2 * j) * a - 4 * b)))
    refine ⟨(j - x) / k, (j - y) / k, by simpa [this], ?_, ?_⟩ <;> dsimp only <;> field_simp
    exacts [by linear_combination -a, by linear_combination b - j * a]

end Maass.Legs.AutomorphicFormDictionary
