import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

def GrdGauss (O : ValuationSubring k₁) (z : L) (W : ValuationSubring L) : Prop :=
  W.comap (algebraMap k₁ L) = O ∧
    ∀ P : Polynomial k₁, (∀ i, P.coeff i ∈ O) → (∃ i, O.valuation (P.coeff i) = 1) →
      W.valuation (Polynomial.aeval z P) = 1

def adjoinIntegralClosure (z : L) : Set L := {x | IsIntegral (Algebra.adjoin k₁ {z}) x}

def GrdSet (p : ℕ) (z : L) : Prop :=
  IsAlgClosed k₁ ∧ p.Prime ∧ CharP k₁ p ∧
    (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) ∧
    IsFunField k₁ L ∧ Transcendental k₁ z ∧
    Algebra.IsSeparable (IntermediateField.adjoin k₁ {z}) L

section Data

variable (O : ValuationSubring k₁) (z : L) {ι : Type} (Wv : ι → ValuationSubring L)
  (Fb : ι → Type) [∀ i, Field (Fb i)] [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)]
  (res : ∀ i, Wv i →+* Fb i)

def GrdData : Prop :=
  Function.Injective Wv ∧ (∀ i, GrdGauss O z (Wv i)) ∧ (∀ W, GrdGauss O z W → ∃ i, Wv i = W) ∧
    ∀ i, Function.Surjective (res i) ∧ (∀ a, res i a = 0 ↔ (Wv i).valuation (a : L) < 1) ∧
      (∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ L c ∈ Wv i),
        res i ⟨_, h⟩ = algebraMap _ (Fb i) (IsLocalRing.residue O ⟨c, hc⟩)) ∧
      IsFunField (IsLocalRing.ResidueField O) (Fb i)

def GrdAt (i : ι) (x : HPlace (IsLocalRing.ResidueField O) (Fb i)) (b : L) (c : O) : Prop :=
  ∃ h : b ∈ Wv i, x.1.valuation (res i ⟨b, h⟩ - algebraMap _ (Fb i) (IsLocalRing.residue O c)) < 1

end Data
