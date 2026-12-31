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

def psi (D : Dat A q) (a : A) : A :=
  (Equiv.ofBijective _ D.dec).symm a ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩

end PsiSemilinearData
end G
end PadicSections
