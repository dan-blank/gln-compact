import ForMathlib.NumberTheory.SphericalFunctions.Hermite

open Finset Matrix IsLocalRing

namespace Science.SphericalFunctions

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

variable (R) in
private theorem exists_ker_smul_eq (g : GL (Fin n) K) :
    ∃ N : ℕ, ∀ k ∈ (GeneralLinearGroup.map (n := Fin n)
        (Ideal.Quotient.mk (maximalIdeal R ^ N))).ker,
      g⁻¹ * GeneralLinearGroup.map (algebraMap R K) k * g ∈ maximalCompact R K n := by
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun p : Fin n × Fin n => g.1 p.1 p.2
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun p : Fin n × Fin n => (g⁻¹).1 p.1 p.2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero (b * a).2) hπ
  have key : ∀ k ∈ (GeneralLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (maximalIdeal R ^ N))).ker, ∀ i j,
      (g⁻¹ * GeneralLinearGroup.map (algebraMap R K) k * g).1 i j ∈ (algebraMap R K).range := by
    intro k hk i j
    have h₁ (i j) : ∃ c, (k.1 - 1) i j = c * (b * a) := by
      have := (GeneralLinearGroup.ext_iff _ _).1 (MonoidHom.mem_ker.1 hk) i j
      have h₂ : (k.1 - 1) i j ∈ maximalIdeal R ^ N := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero]
        refine this.trans ?_
        simp only [Units.val_one, one_apply]
        split_ifs <;> simp
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h₂
      obtain ⟨c, hc⟩ := h₂
      exact ⟨c * u⁻¹, by rw [← Submonoid.coe_mul, hu, ← hc, mul_assoc, Units.inv_mul_cancel_left]⟩
    have h₂ : (g⁻¹ * GeneralLinearGroup.map (algebraMap R K) k * g).1 =
        1 + (g⁻¹).1 * (k.1 - 1).map (algebraMap R K) * g.1 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), mul_sub, sub_mul,
        mul_one, Units.inv_mul, add_sub_cancel]
      rfl
    rw [h₂, Matrix.add_apply, mul_apply]
    refine add_mem ?_ (sum_mem fun l _ => ?_)
    · rw [one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    rw [mul_apply, sum_mul]
    refine sum_mem fun l' _ => ?_
    obtain ⟨c, hc⟩ := h₁ l' l
    have := (algebraMap R K).range.mul_mem ((algebraMap R K).range.mul_mem (hb (i, l')) ⟨c, rfl⟩)
      (ha (l, j))
    convert this using 1
    simp only [map_apply, hc, map_mul, Algebra.smul_def]
    ring
  refine ⟨N, fun k hk => (mem_maximalCompact_iff _).2 ⟨key k hk, ?_⟩⟩
  simpa only [_root_.mul_inv_rev, inv_inv, map_inv, mul_assoc] using key k⁻¹ (inv_mem hk)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem orbit_eq_range (g : GL (Fin n) K) :
    MulAction.orbit (maximalCompact R K n) (g : _ ⧸ maximalCompact R K n) =
      Set.range fun k : GL (Fin n) R =>
        ((GeneralLinearGroup.map (algebraMap R K) k * g :) : _ ⧸ maximalCompact R K n) := by
  ext y
  exact ⟨fun ⟨⟨_, k, rfl⟩, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨⟨_, k, rfl⟩, h⟩⟩

variable [Finite (IsLocalRing.ResidueField R)]

theorem finite_orbit (g : GL (Fin n) K) :
    (MulAction.orbit (maximalCompact R K n) (g : _ ⧸ maximalCompact R K n)).Finite := by
  obtain ⟨N, hN⟩ := exists_ker_smul_eq R g
  have : Finite (R ⧸ maximalIdeal R) := ‹_›
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) N
  set H := (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk (maximalIdeal R ^ N))).ker
  have : Finite (GL (Fin n) R ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range fun q : GL (Fin n) R ⧸ H =>
    ((GeneralLinearGroup.map (algebraMap R K) q.out * g :) : _ ⧸ maximalCompact R K n)).subset ?_
  rw [orbit_eq_range]
  rintro _ ⟨k, rfl⟩
  refine ⟨k, QuotientGroup.eq.2 ?_⟩
  have := hN _ (QuotientGroup.eq.1 (Quotient.out_eq (k : GL (Fin n) R ⧸ H)))
  simpa only [_root_.mul_inv_rev, map_inv, map_mul, mul_assoc] using this

end Science.SphericalFunctions
