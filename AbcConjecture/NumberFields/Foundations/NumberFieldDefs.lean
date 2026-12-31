module
public import AbcConjecture.NumberFields.Foundations.LiouvilleRule
public import AbcConjecture.NumberFields.Foundations.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialClass
public import AbcConjecture.Preliminaries.WittJets.AuxiliaryPolynomial
public import AbcConjecture.Preliminaries.WittJets.OrderEstimate
import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.GenericPoints
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination
public import AbcConjecture.Foundations.WittJets.PrimeClasses.Families
public import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.GenericPoints

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.UniformInequality
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcFoundations.WittJets.PrimeClasses (ex)

def TT (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def GG (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def kA (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (TT m * (l + s + 1) + GG d κ (d + 1))

def HasCertificateAt (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      bar p _ K h ∈ PolyClassMulDegLe p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

section Field
variable {F : Type} [Field F] [NumberField F]
def lh (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def lD (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

end Field

def rN (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def lN (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def aN (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := rN d t * cF d (rN d t) + J₀ + Q + 1

end AbcNumberFields.UniformInequality
