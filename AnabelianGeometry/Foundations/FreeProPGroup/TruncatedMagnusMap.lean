import Mathlib

namespace PadicSections
namespace U

def LemD.Rel (R : Type) [CommRing R] (X : Type) (N : ℕ) :
    FreeAlgebra R X → FreeAlgebra R X → Prop :=
  fun a b => ∃ l : List X, N ≤ l.length ∧ a = (l.map (FreeAlgebra.ι R)).prod ∧ b = 0

abbrev LemD.Trunc (R : Type) [CommRing R] (X : Type) (N : ℕ) : Type :=
  RingQuot (LemD.Rel R X N)

noncomputable def LemD.gen (R : Type) [CommRing R] {X : Type} (N : ℕ) (x : X) :
    LemD.Trunc R X N :=
  RingQuot.mkAlgHom R (LemD.Rel R X N) (FreeAlgebra.ι R x)

def LemD.ab (p : ℕ) {X : Type} [DecidableEq X] : FreeGroup X →* Multiplicative (X → ZMod p) :=
  FreeGroup.lift fun x => Multiplicative.ofAdd (Pi.single x 1)

abbrev LemD.Y (p : ℕ) {X : Type} (x₁ : X) : Type := Option ({i : X // i ≠ x₁} × Fin p)

def LemD.basis (p : ℕ) {X : Type} (x₁ : X) : LemD.Y p x₁ → FreeGroup X
  | none => FreeGroup.of x₁ ^ p
  | some (i, a) => FreeGroup.of x₁ ^ (a : ℕ) * FreeGroup.of i.1 * (FreeGroup.of x₁ ^ (a : ℕ))⁻¹

def LemD.psi (p : ℕ) {X : Type} (x₁ : X) : FreeGroup (LemD.Y p x₁) →* FreeGroup X :=
  FreeGroup.lift (LemD.basis p x₁)

def LemD.H (p : ℕ) {X : Type} [DecidableEq X] (x₁ : X) : Subgroup (FreeGroup X) where
  carrier := {g | Multiplicative.toAdd (LemD.ab p g) x₁ = 0}
  mul_mem' := by intro a b ha hb; simp_all
  one_mem' := by simp
  inv_mem' := by intro a ha; simp_all

def LemD.Free : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [DecidableEq X] (x₁ : X),
    Function.Injective (LemD.psi p x₁) ∧ (LemD.psi p x₁).range = LemD.H p x₁

end U
end PadicSections
