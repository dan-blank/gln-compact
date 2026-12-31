import Mathlib

namespace PadicSections
namespace G.PrimitiveCharacterLevel

def red (l n₀ n : ℕ) (h : n₀ ≤ n) : (ZMod (l ^ n))ˣ →* (ZMod (l ^ n₀))ˣ :=
  Units.map (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ n₀))).toMonoidHom

def prim {D : Type} [CommGroup D] (l n : ℕ) (κ : (ZMod (l ^ n))ˣ →* D) : Prop :=
  ∃ x : (ZMod (l ^ n))ˣ, ((x : ZMod (l ^ n)).val : ℤ) ≡ 1 [ZMOD ((l ^ (n - 1) : ℕ) : ℤ)] ∧ κ x ≠ 1

end G.PrimitiveCharacterLevel

end PadicSections
