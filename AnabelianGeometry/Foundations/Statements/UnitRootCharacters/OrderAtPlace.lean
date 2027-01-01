import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def Og (v : B.HPlace ka K) (x : K) (k : ℤ) : Prop := ∀ t, B.IsUnif v t → v.1.valuation x ≤ v.1.valuation t ^ k
def UnitIdelesOneModDivisor (f : B.HDiv ka K) : Subgroup (Ide ka K) := Subgroup.closure {x | IsUnitAtAllPlaces x ∧ ∀ v, Og v (ideleComponentFamily x v - 1) (f v)}
def IsHeckeCharacterModDivisor {R : Type} [CommMonoid R] (f : B.HDiv ka K) (ch : Ide ka K →* Rˣ) : Prop := 0 ≤ f ∧ (∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) ∧
  (∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → ch x = 1) ∧ ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1
def PrD {R : Type} [CommMonoid R] (f : B.HDiv ka K) (ch : Ide ka K →* Rˣ) : Prop := IsHeckeCharacterModDivisor f ch ∧ ∀ f', IsHeckeCharacterModDivisor f' ch → f ≤ f'
def GsD {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (EllAdicAlgClosure l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K)
    (ch : Ide ka K →* (EllAdicAlgClosure l)ˣ) (f : B.HDiv ka K) : EllAdicAlgClosure l :=
  ∑ᶠ u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0), (ch (piE pi (-K0 - f) * (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1) : EllAdicAlgClosure l) *
    ψ (om (onF f.support (piE pi (-K0 - f) * (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1)))
def ForAllAdditiveCharacterData (P : ∀ (l _ : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (_ : ℤ) (_ : B.HDiv ka K) (_ : (B.HPlace ka K → K) →ₗ[ka] ka)
    (_ : AddChar ka (EllAdicAlgClosure l)) (_ : B.HPlace ka K → Kˣ), Prop) : Prop := ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] g K0 om ψ pi, FunctionalEquationEnv g K0 om ψ pi → P l p ka K g K0 om ψ pi
def HeckeFunctionalEquation : Prop := ForAllAdditiveCharacterData fun l _ _ ka _ _ _ _ g K0 om ψ pi => ∀ f ch, PrD f ch → f ≠ 0 → ∀ j : ℤ, cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch f.support (2 * g - 2 + f.deg - j) =
  (Nat.card ka : EllAdicAlgClosure l) ^ (g - 1 - j) * GsD ψ om pi K0 ch⁻¹ f * cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch⁻¹ f.support j
def GaussSumProductFormula : Prop := ForAllAdditiveCharacterData fun l _ _ ka _ _ _ _ _ K0 om ψ pi => ∀ f ch, PrD f ch → GsD ψ om pi K0 ch f * GsD ψ om pi K0 ch⁻¹ f = (Nat.card ka : EllAdicAlgClosure l) ^ f.deg
def HeckeReciprocalRoots : Prop := ForAllAdditiveCharacterData fun l _ _ ka _ _ _ _ g K0 om ψ pi => ∀ f ch, PrD f ch → f ≠ 0 → ∃ Bp : Multiset (EllAdicAlgClosure l),
  (∀ m : ℕ, 1 ≤ m → tS pi f.support (fun _ => (1 : EllAdicAlgClosure l)) ch m = -ps Bp m ∧ tS pi f.support (fun _ => (1 : EllAdicAlgClosure l)) ch⁻¹ m = -ps (Bp.map fun b => (Nat.card ka : EllAdicAlgClosure l) / b) m) ∧
  (∀ b ∈ Bp, ‖b‖ = 1) ∧ (Bp.card : ℤ) = 2 * g - 2 + f.deg ∧ Bp.prod = (-1) ^ Bp.card * ((Nat.card ka : EllAdicAlgClosure l) ^ (g - 1) * GsD ψ om pi K0 ch⁻¹ f)
def HeckeReciprocalRootsReduction : Prop := HeckeFunctionalEquation → GaussSumProductFormula → HeckeReciprocalRoots
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
