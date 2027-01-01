import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Loc

structure D6 (O R W : Type) [CommRing O] [CommRing R] [Algebra O R] where
  (p : O) (C : ℕ) (x : R) (H H' : Submodule O R) (B Λ : ℤ → Submodule O R) (U : Finset R)
  (dp : W → ℕ) (g : ℕ → W → R) (Z : ℚ → (W →₀ O) → Prop)

variable {O R W : Type} [CommRing O] [CommRing R] [Algebra O R] (D : D6 O R W)

end Loc
end G
end PadicSections
