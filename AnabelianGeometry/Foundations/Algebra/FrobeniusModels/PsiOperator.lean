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

def T {t : ℕ} (D : Dat A q) (H : Fin t → A) (d : Fin t → ℕ) (a : A) : A :=
  psi D ((∏ j, H j ^ d j) * a)

def xw {t : ℕ} (q : ℕ) : List (Fin t → ℕ) → Fin t → ℕ
  | [] => 0
  | d :: u => d + q • xw q u

def Semi : Prop :=
  ∀ (A : Type) [CommRing A] (q : ℕ) [NeZero q] (D : Dat A q) (a a' b : A),
    psi D (a + a') = psi D a + psi D a' ∧ psi D (D.si b * a) = b * psi D a

end PsiSemilinearData
end G
end PadicSections
