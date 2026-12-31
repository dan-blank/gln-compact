import AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.RootsOfUnity

namespace PadicSections
namespace G

variable {p : ℕ} {E A : Type} [Field E] [Field A] [Algebra E A]

variable {N : Subgroup (GaloisClosureAutGroup E A)} {x : GaloisClosureAutGroup E A} {n : ℕ} {ζ α : A}

theorem primitiveRoot_pow_eq_pow_mod (hζ : IsPrimitiveRoot ζ n) (a : ℕ) : ζ ^ a = ζ ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem primitiveRoot_pow_eq_pow_iff_natCast_eq (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [ZMod.natCast_eq_natCast_iff', primitiveRoot_pow_eq_pow_mod hζ a, primitiveRoot_pow_eq_pow_mod hζ b]
  constructor
  · intro h
    exact hζ.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  · intro h
    rw [h]

end G
end PadicSections
