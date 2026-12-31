import Mathlib

namespace PadicSections
namespace G

theorem primitiveRoot_pow_eq_pow_iff_modEq {F : Type} [Field F] {z : F} {n : ℕ} (hz : IsPrimitiveRoot z n)
    (hn : 0 < n) {i j : ℕ} : z ^ i = z ^ j ↔ i ≡ j [MOD n] := by
  rw [hz.eq_orderOf]
  exact (hz.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq

end G
end PadicSections
