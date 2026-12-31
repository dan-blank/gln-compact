import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part21

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Multiplicative ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (τ φ : Y.Q →* Multiplicative ℤ_[p])
variable {τ φ}
variable {S} {E E' : Y.Q → ℤ_[p]}
theorem k1_2 (Y : Su p) {x : ℤ_[p]} (h : (p : ℤ_[p]) ∣ 2 * x) : (p : ℤ_[p]) ∣ x := (PadicInt.prime_p.dvd_or_dvd h).resolve_left fun o =>
  Y.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (Int.natCast_dvd_natCast.1 (by simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 2).1 (by simpa using o))))
theorem padicInt_isUnit_of_not_prime_dvd {x : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ x) : IsUnit x := by rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at h
end ProPGrothendieck.CurveTowers.A.P
