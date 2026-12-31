import Mathlib
import AlgebraicGeometry.Resolution.Derivations.DerivativeIdeal
import AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Hironaka

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def IsDBalanced (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i)

theorem isDBalanced_iff (I : X.IdealSheafData) (m : ℕ) :
    IsDBalanced k p I m ↔ ∀ i < m, derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem IsDBalanced.pow_le {I : X.IdealSheafData} {m : ℕ} (h : IsDBalanced k p I m)
    {i : ℕ} (hi : i < m) : derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem isDBalanced_of_pow_le {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i)) : IsDBalanced k p I m :=
  h

theorem isDBalanced_one (I : X.IdealSheafData) : IsDBalanced k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : derivIdealSheafIter k p 0 I = I := derivIdealSheafIter_zero k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

noncomputable def maxContactIdeal (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  derivIdealSheafIter k p (m - 1) I

@[simp] theorem maxContactIdeal_eq (I : X.IdealSheafData) (m : ℕ) :
    maxContactIdeal k p I m = derivIdealSheafIter k p (m - 1) I :=
  rfl

theorem maxContactIdeal_one (I : X.IdealSheafData) : maxContactIdeal k p I 1 = I :=
  rfl

theorem maxContactIdeal_ideal (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (maxContactIdeal k p I m).ideal U =
      @derivIdealIter k _ _ _ (sectionsAlgebra k p U.1) (m - 1) (I.ideal U) :=
  derivIdealSheafIter_ideal k p (m - 1) I U

def IsMaxContactInvariant (I : X.IdealSheafData) (m : ℕ) : Prop :=
  maxContactIdeal k p I m * derivIdealSheaf k p I ≤ I

theorem isMaxContactInvariant_of_mul_le {I : X.IdealSheafData} {m : ℕ}
    (h : maxContactIdeal k p I m * derivIdealSheaf k p I ≤ I) : IsMaxContactInvariant k p I m :=
  h

end Hironaka
