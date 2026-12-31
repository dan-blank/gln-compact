import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.DegreeStatements
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ConstantsFinite
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupFromParts
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusExtension
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Limit
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem pow_pow_eq_pow_pow_mod₅ {R : Type} [Monoid R] {p n : ℕ} {x : R} (hx : x ^ (p ^ n) = x) (d : ℕ) :
    x ^ (p ^ d) = x ^ (p ^ (d % n)) := by
  have key : ∀ q : ℕ, x ^ (p ^ (n * q)) = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  calc x ^ (p ^ d) = x ^ (p ^ (n * (d / n)) * p ^ (d % n)) := by rw [← pow_add, Nat.div_add_mod]
    _ = (x ^ (p ^ (n * (d / n)))) ^ (p ^ (d % n)) := pow_mul _ _ _
    _ = x ^ (p ^ (d % n)) := by rw [key]

end HR
end G
end PadicSections
