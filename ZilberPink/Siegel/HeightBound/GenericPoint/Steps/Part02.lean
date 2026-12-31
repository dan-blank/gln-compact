import ZilberPink.Siegel.HeightBound.GeometricStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)

theorem pow_add_one_mul_le_add_two_pow (K n c : ℕ) :
    (((K + 1) ^ n + 1) ^ n + 1) * c * K ^ n ≤ (K + 2) ^ ((n + 1) * n + 1 + c + n) := by
  have s1 : ∀ a e : ℕ, a ≤ (K + 2) ^ e → a + 1 ≤ (K + 2) ^ (e + 1) := by
    intro a e h
    have : 0 < (K + 2) ^ e := by positivity
    rw [pow_succ]
    nlinarith
  have h1 := s1 _ _ (Nat.pow_le_pow_left (show K + 1 ≤ K + 2 by omega) n)
  have h2 := s1 (((K + 1) ^ n + 1) ^ n) ((n + 1) * n) (by rw [pow_mul]; exact Nat.pow_le_pow_left h1 n)
  have h3 : c ≤ (K + 2) ^ c := (Nat.lt_pow_self (by omega)).le
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul h2 h3) (Nat.pow_le_pow_left (by omega) n)

end SiegelZilberPink.SiegelHeightBound
