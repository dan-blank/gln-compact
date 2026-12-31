module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Cech

open MvPolynomial

variable {ι : Type*} {B : Type*} [CommRing B]

structure GradedFreeComplex (ι : Type*) (B : Type*) [CommRing B] where
  rank : ℕ → ℕ
  twist : (j : ℕ) → Fin (rank j) → ℤ
  diff : (j : ℕ) → Matrix (Fin (rank j)) (Fin (rank (j + 1))) (MvPolynomial ι B)
  homogeneous : ∀ j k l, diff j k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = twist (j + 1) l - twist j k ∧ (diff j k l).IsHomogeneous n
  diff_mul_diff : ∀ j, diff j * diff (j + 1) = 0

end AbcNumberFields.ThetaHeights.Cech
