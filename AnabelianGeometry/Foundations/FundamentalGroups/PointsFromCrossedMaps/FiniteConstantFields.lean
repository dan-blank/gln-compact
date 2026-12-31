import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FixedElementsStatement
import AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.ConstantsAndFixedFields

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionConjugation

open HE Polynomial

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

def TT (K : Type) [Field K] (p m : ℕ) : Set (Cl K) := {x | x ^ (p ^ m) = x}

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₁₁ {p : ℕ} {y : Cl K} {a : ℕ} (h : y ^ (p ^ a) = y) (b : ℕ) : y ^ (p ^ (a * b)) = y := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

end ConstantExtensionConjugation
end G
end PadicSections
