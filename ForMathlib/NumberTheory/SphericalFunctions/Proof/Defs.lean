import ForMathlib.Algebra.SquareZeroUnits.Defs
import ForMathlib.Analysis.WeylIntegration.Defs
import ForMathlib.NumberTheory.SphericalFunctions.Defs

open Finset

noncomputable section

namespace Science.SphericalFunctions

section Polynomials

open MvPolynomial

variable {A : Type*} [CommRing A] {n : ℕ}

def insertPerm (p q : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans (σ.optionCongr.trans (finSuccEquiv' q).symm)

def alt (f : MvPolynomial (Fin n) A) : MvPolynomial (Fin n) A :=
  ∑ w : Equiv.Perm (Fin n), Equiv.Perm.sign w • rename w f

variable (n) in
def kernel (t : A) : MvPolynomial (Fin n) A := ∏ i, ∏ j ∈ Ioi i, (X i - C t * X j)

variable (A n) in
def vdm : MvPolynomial (Fin n) A := ∏ i, ∏ j ∈ Ioi i, (X i - X j)

variable (n) in
def staircase : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (WeylIntegration.delta n i).toNat

def blockKernel (t : A) (l : Fin n → ℕ) : MvPolynomial (Fin n) A :=
  ∏ i, ∏ j ∈ Ioi i, (X i - C (if l i = l j then 0 else t) * X j)

def IsGradedSeries {σ : Type*} (w : σ → ℕ) (F : PowerSeries (MvPolynomial σ A)) : Prop :=
  ∀ d, IsWeightedHomogeneous w (PowerSeries.coeff d F) d

def laurentX (n : ℕ) (i : Fin n) : (AddMonoidAlgebra ℂ (Fin n → ℤ))ˣ :=
  ⟨.single (Pi.single i 1) 1, .single (-Pi.single i 1) 1,
    by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def],
    by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]⟩

end Polynomials

end Science.SphericalFunctions
