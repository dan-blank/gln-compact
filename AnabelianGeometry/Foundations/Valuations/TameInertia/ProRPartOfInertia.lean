import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Defs

namespace PadicSections
namespace G

theorem pow_eq_pow_mod_of_pow_eq_one₇ {M : Type} [Monoid M] {z : M} {m : ℕ} (hm : z ^ m = 1) (x : ℕ) :
    z ^ x = z ^ (x % m) := by
  conv_lhs => rw [← Nat.mod_add_div x m, pow_add, pow_mul, hm, one_pow, mul_one]

end G
end PadicSections
