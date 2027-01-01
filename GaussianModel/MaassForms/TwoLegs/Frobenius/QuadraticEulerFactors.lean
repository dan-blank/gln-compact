import GaussianModel.MaassForms.TwoLegs.Covers.Defs
import GaussianModel.Foundations.Motives.Conductors.EulerFactors

namespace Maass.Legs.Frobenius
open GaussianFoundations NumberField Filter GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement Module
open GaussianFoundations.Ideles (Place pnorm)

variable {F : Type} [Field F] [NumberField F] {p j : ℕ} {𝔭 𝔮 𝔯 : Place F}

theorem mem_of_pow_eq {k : ℕ} (pos : 0 < k) (e : pnorm 𝔭 ^ k = p ^ j) : (p : 𝓞 F) ∈ 𝔭.asIdeal := 𝔭.2.mem_of_pow_mem j (by
  rw [← Nat.cast_pow, ← e, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ pos)

theorem mem_of_eq (e : pnorm 𝔭 = p ^ j) : (p : 𝓞 F) ∈ 𝔭.asIdeal := mem_of_pow_eq (j := j) one_pos (by simpa)

theorem eventually_above {Q : Place F → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) : ∀ᶠ p : ℕ in atTop, ∀ 𝔭, p ≤ pnorm 𝔭 → Q 𝔭 := by
  obtain ⟨n, b⟩ := ((eventually_cofinite.1 h).image pnorm).bddAbove
  exact (eventually_gt_atTop n).mono fun p l 𝔭 le => by_contra fun no => (le.trans (b ⟨𝔭, no, rfl⟩)).not_gt l

variable (two : finrank ℚ F = 2)
include two

theorem eventually_splits : ∀ᶠ p : ℕ in atTop, p.Prime → Splits F p ∨ ∃ 𝔭 : Place F, pnorm 𝔭 = p ^ 2 := by
  filter_upwards [eventually_gt_atTop (discr F).natAbs] with p l hp
  have N : (Ideal.span {(p : 𝓞 F)}).absNorm = p ^ 2 := by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, two]
  obtain ⟨I, max, le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)}) fun e => by
    rw [e, Ideal.absNorm_top] at N; have := hp.two_le; nlinarith
  obtain ⟨J, e⟩ := Ideal.dvd_iff_le.2 le
  have nz : I * J ≠ 0 := by simp [← e, hp.ne_zero]
  rw [e, map_mul] at N
  obtain ⟨k, le, n⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ N)
  let 𝔭 : Place F := ⟨I, max.isPrime, left_ne_zero_of_mul nz⟩
  interval_cases k
  · exact absurd (Ideal.absNorm_eq_one_iff.1 n) max.ne_top
  swap; exact .inr ⟨𝔭, n⟩
  rw [pow_one] at n
  have n' : J.absNorm = p := mul_left_cancel₀ hp.ne_zero (by rw [← sq, ← N, n])
  refine .inl ⟨𝔭, ⟨J, Ideal.isPrime_of_irreducible_absNorm (n' ▸ hp), right_ne_zero_of_mul nz⟩, fun same => ?_, n, n'⟩
  obtain rfl : I = J := congrArg (·.asIdeal) same
  have := Fact.mk hp
  have := map_dvd Ideal.absNorm (pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) I 2 (by simp [hp.ne_zero]) (by simp [Ideal.map_span, e, sq]))
  rw [absNorm_differentIdeal F, pow_one, n] at this
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) this).not_gt l

variable (hp : p.Prime)
include hp

end Maass.Legs.Frobenius
