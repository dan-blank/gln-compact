import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

noncomputable section

universe u

namespace PadicSections
namespace Z

open B V

def GaussRingOfKummerExtension : Prop :=
  ∀ (F : Type u) [Field F] (A : ValuationSubring F) (Fb : Type u) [Field Fb] (res : A →+* Fb),
    Function.Surjective res → (∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) →
    ∀ (F' : Type u) [Field F'] [Algebra F F'] (N : ℕ) (y : F') (f : F), 0 < N →
    y ^ N = algebraMap F F' f → Algebra.adjoin F {y} = ⊤ → Module.finrank F F' = N →
    ∀ hf : f ∈ A, A.valuation f = 1 →
    Irreducible (Polynomial.X ^ N - Polynomial.C (res ⟨f, hf⟩)) →
    ∃ B : ValuationSubring F', (∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) ∧
      (∀ B2 : ValuationSubring F', (∀ a : F, algebraMap F F' a ∈ B2 ↔ a ∈ A) → B2 = B) ∧
      (∀ z : F', ∃ a : F, B.valuation z = B.valuation (algebraMap F F' a)) ∧
      ∃ hy : y ∈ B, ∃ ι : Fb →+* IsLocalRing.ResidueField B,
        (∀ (a : F) (ha : a ∈ A) (ha' : algebraMap F F' a ∈ B),
          ι (res ⟨a, ha⟩) = IsLocalRing.residue B ⟨algebraMap F F' a, ha'⟩) ∧
        IntermediateField.adjoin ι.fieldRange {IsLocalRing.residue B ⟨y, hy⟩} = ⊤ ∧
        Module.finrank ι.fieldRange (IsLocalRing.ResidueField B) = N

def ValuationEqInExtension : Prop :=
  ∀ (F F' : Type u) [Field F] [Field F'] [Algebra F F'] (A : ValuationSubring F)
    (B : ValuationSubring F'), (∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) →
    ∀ a b : F, A.valuation a = A.valuation b →
      B.valuation (algebraMap F F' a) = B.valuation (algebraMap F F' b)

def FiniteExtensionIsFunctionField₃ : Prop :=
  ∀ (k K L : Type u) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L], IsAlgClosed k → FiniteDimensional K L → IsFunField k K → IsFunField k L

def DegreeOverSimpleSubfield : Prop :=
  ∀ (K F F' : Type u) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] (N : ℕ) (x : F), 0 < N → Module.finrank F F' = N →
    0 < Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F →
    Module.finrank (IntermediateField.adjoin K ({algebraMap F F' x} : Set F')) F' =
      N * Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F

end Z
end PadicSections
