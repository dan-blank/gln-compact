import Mathlib
import AbcConjecture.NumberFields.Foundations.Statement

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial

abbrev BinaryFormRing (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure Form (a N : ℕ) (G : (BinaryFormRing F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def res (G H : (BinaryFormRing F)[X]) : BinaryFormRing F := Algebra.norm (BinaryFormRing F) (AdjoinRoot.mk G H)

def dv (i : Fin 2) (G : (BinaryFormRing F)[X]) : (BinaryFormRing F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def fD (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) : (BinaryFormRing F)[X] :=
  C (MvPolynomial.C α) * dv 0 G + C (MvPolynomial.C β) * dv 1 G + C lam * derivative G

end Defs

end AbcNumberFields.D
