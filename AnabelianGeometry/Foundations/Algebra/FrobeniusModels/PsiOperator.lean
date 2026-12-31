import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PsiSemilinearData

structure Dat (A : Type) [CommRing A] (q : ℕ) where
  si : A →+* A
  y : A
  dec : Function.Bijective (fun b : Fin q → A => ∑ i, si (b i) * y ^ (i : ℕ))

variable {A : Type} [CommRing A] {q : ℕ} [NeZero q]

end PsiSemilinearData
end G
end PadicSections
