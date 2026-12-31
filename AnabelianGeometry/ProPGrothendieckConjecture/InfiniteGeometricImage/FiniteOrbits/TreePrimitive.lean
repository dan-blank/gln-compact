import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.PrimitiveKillsPairing
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.RightTranslationExtension

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup
theorem exists_character_span_over_normal {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (N : Subgroup Q) [N.Normal] (hp : IsPGroup p (Q ⧸ N)) {x : Q} (hx : x ∉ N) :
    ∃ (U : Subgroup Q) (χ : Q → ZMod p), N ≤ U ∧ x ∈ U ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧ (∀ n ∈ N, χ n = 0) ∧ χ x = 1 ∧ ∀ u ∈ U, χ u ≠ 0 → ∃ z : ℤ, (u ^ z)⁻¹ * x ∈ N := by
  classical
  let π := QuotientGroup.mk' N
  have x1 : π x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).1 h)
  obtain ⟨j, hj⟩ := hp (π x)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one hj)
  have i0 : i ≠ 0 := fun h => x1 (orderOf_eq_one_iff.1 (by rw [hi, h, pow_zero]))
  have dv : (p : ℤ) ∣ orderOf (π x) := by rw [hi]; exact_mod_cast dvd_pow_self p i0
  have wd : ∀ a b : ℤ, π x ^ a = π x ^ b → (a : ZMod p) = b := fun a b h => (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).2 (dv.trans (zpow_eq_zpow_iff_modEq.1 h).dvd)
  let χ : Q → ZMod p := fun u => if h : ∃ a : ℤ, π x ^ a = π u then (h.choose : ZMod p) else 0
  have hχ : ∀ u (a : ℤ), π x ^ a = π u → χ u = a := fun u a h => by
    have H : ∃ a : ℤ, π x ^ a = π u := ⟨a, h⟩
    simp only [χ, dif_pos H]
    exact wd _ _ (H.choose_spec.trans h.symm)
  have n1 : ∀ n ∈ N, π x ^ (0 : ℤ) = π n := fun n h => by rw [zpow_zero]; exact ((QuotientGroup.eq_one_iff n).2 h).symm
  refine ⟨(Subgroup.zpowers (π x)).comap π, χ, fun n h => Subgroup.mem_zpowers_iff.2 ⟨0, n1 n h⟩, Subgroup.mem_zpowers_iff.2 ⟨1, zpow_one _⟩, fun u hu v hv => ?_, fun n h => by simpa using hχ n 0 (n1 n h),
    by simpa using hχ x 1 (zpow_one _), fun u hu c => ?_⟩
  · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hu
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 hv
    rw [hχ _ _ ha, hχ _ _ hb, hχ (u * v) (a + b) (by rw [zpow_add, ha, hb, map_mul]), Int.cast_add]
  · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hu
    rw [hχ _ _ ha, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at c
    obtain ⟨s, t, st⟩ := (((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 c).pow_left (m := i)).symm
    have o : π x ^ ((p : ℤ) ^ i) = 1 := by rw [← Nat.cast_pow, zpow_natCast, ← hi, pow_orderOf_eq_one]
    refine ⟨s, (QuotientGroup.eq_one_iff _).1 (show π _ = 1 from ?_)⟩
    rw [map_mul, map_inv, map_zpow, ← ha, inv_mul_eq_one, ← zpow_mul', ← zpow_one (π x), ← zpow_mul, one_mul, ← st, zpow_add, zpow_mul' _ t, o, one_zpow, mul_one]
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
end ProPGrothendieck.SO.FiniteOrbits₃
