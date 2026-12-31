import Mathlib

namespace PadicSections
namespace G.BernoulliDigitMixedDifference

variable {R : Type} [CommRing R]

noncomputable def bernoulliOneOfFraction (m : ℤ) (D : ℕ) : R :=
  ((m % (D : ℤ) : ℤ) : R) * Ring.inverse (D : R) - Ring.inverse (2 : R)

def jj {p : ℕ} (φ : ZMod p → ZMod p → R) (j : ZMod p × ZMod p) : R :=
  φ j.1 j.2 - φ (j.1 - 1) j.2 - φ j.1 (j.2 - 1) + φ (j.1 - 1) (j.2 - 1)

noncomputable def cc (p N : ℕ) [NeZero p] [NeZero N] (φ : ZMod p → ZMod p → R) (f : ZMod N × ZMod N → R) : R :=
  Ring.inverse (p : R) * ∑ x : ZMod N × ZMod N, f x *
    ∑ j : ZMod p × ZMod p, jj φ j *
      bernoulliOneOfFraction ((x.1.val : ℤ) * p - (j.1.val : ℤ) * N) (p * N) *
      bernoulliOneOfFraction ((x.2.val : ℤ) * p - (j.2.val : ℤ) * N) (p * N)

end G.BernoulliDigitMixedDifference

end PadicSections
