import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Independence

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticFunctionSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

instance finiteDimensional_degreeLT (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv K n).symm

variable {f : K[X]}

end HyperellipticFunctionSpace
end K
end PadicSections

end
