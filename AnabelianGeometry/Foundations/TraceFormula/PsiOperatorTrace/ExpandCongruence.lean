import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PsiOnFractions

open Polynomial

abbrev VanishingPolyWithZero {R : Type} [CommRing R] (Y : Finset R) : R[X] := X * ∏ a ∈ Y, (X - C a)

theorem monic_Ep {R : Type} [CommRing R] (Y : Finset R) : (VanishingPolyWithZero Y).Monic :=
  monic_X.mul (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a)

end PsiOnFractions
end G
end PadicSections
