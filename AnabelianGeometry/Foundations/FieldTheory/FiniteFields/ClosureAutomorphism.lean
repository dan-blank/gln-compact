import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.Layer

noncomputable section

namespace PadicSections
namespace G
namespace RtL_SepOf_Aut

open Classical

variable {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem pow_mul_id {x : k} {m : ℕ} (hx : x ^ p ^ m = x) (q : ℕ) : x ^ p ^ (m * q) = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem pow_mod {x : k} {m : ℕ} (hx : x ^ p ^ m = x) (i : ℕ) : x ^ p ^ i = x ^ p ^ (i % m) := by
  conv_lhs => rw [← Nat.div_add_mod i m, pow_add, pow_mul, pow_mul_id p hx]

theorem pow_modEq {x : k} {m i j : ℕ} (hx : x ^ p ^ m = x) (h : i ≡ j [MOD m]) : x ^ p ^ i = x ^ p ^ j := by
  rw [pow_mod p hx i, pow_mod p hx j, h]

def per (h : PadicSections.V.IsAlgebraicOverFiniteField k) (x : k) : ℕ := Nat.find (LayerFrobenius.exists_pow_prime_pow_eq_self₂ p h x)

def cf (h : PadicSections.V.IsAlgebraicOverFiniteField k) (β : ℕ → ℕ) (x : k) : k := x ^ p ^ β (per p h x)

end RtL_SepOf_Aut
end G
end PadicSections
