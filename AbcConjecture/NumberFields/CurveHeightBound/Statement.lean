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

structure Data (a N : ℕ) (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : Form a N G
  dataLamIsHomogeneous : lam.IsHomogeneous (a - 1)
  irr : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : BinaryFormRing F, h ∣ res G (derivative G) → h ∣ res G (fD G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

end Defs

section Heights
variable {F : Type} [Field F] [NumberField F]
def hP {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcVojtaHyperbolicity.ht (P.coeff m)
def hG (G : (BinaryFormRing F)[X]) : ℝ := ∑ i ∈ G.support, hP (G.coeff i)
end Heights

end AbcNumberFields.D
