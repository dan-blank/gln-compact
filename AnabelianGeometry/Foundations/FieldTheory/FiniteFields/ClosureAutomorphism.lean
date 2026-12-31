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

end RtL_SepOf_Aut
end G
end PadicSections
