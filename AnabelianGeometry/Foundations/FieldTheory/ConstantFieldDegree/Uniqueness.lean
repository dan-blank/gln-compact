import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

theorem galoisField_pow_prime_pow_eq_self (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) (y : GaloisField p n) :
    y ^ (p ^ n) = y := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  have h := FiniteField.pow_card y
  rwa [Fintype.card_eq_nat_card, GaloisField.card p n hn] at h

end G
end PadicSections

end
