import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FixedElementsStatement

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldValuation

open HE

variable {K : Type} [Field K]

theorem val_const {p : ℕ} (hp : p.Prime) (u : ValuationSubring (Cl K)) {x : Cl K} {n : ℕ}
    (hn : 1 ≤ n) (hx : x ^ (p ^ n) = x) (h0 : x ≠ 0) : u.valuation x = 1 := by
  set v := u.valuation x with hv
  have hv0 : v ≠ 0 := by simpa [hv] using h0
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have hvv : v ^ (p ^ n) = v := by rw [hv, ← map_pow, hx]
  have hsplit : v ^ (p ^ n) = v ^ (p ^ n - 1) * v := by
    rw [← pow_succ]; congr 1; omega
  rcases lt_trichotomy v 1 with h | h | h
  · exfalso
    have h1 : v ^ (p ^ n - 1) < 1 := pow_lt_one₀ zero_le h (by omega)
    have : v ^ (p ^ n - 1) * v < v := mul_lt_of_lt_one_left (zero_lt_iff.2 hv0) h1
    rw [← hsplit, hvv] at this
    exact lt_irrefl _ this
  · exact h
  · exfalso
    have h1 : 1 < v ^ (p ^ n - 1) := one_lt_pow₀ h (by omega)
    have : v < v ^ (p ^ n - 1) * v := lt_mul_of_one_lt_left (zero_lt_iff.2 hv0) h1
    rw [← hsplit, hvv] at this
    exact lt_irrefl _ this

end ConstantFieldValuation
end G
end PadicSections
