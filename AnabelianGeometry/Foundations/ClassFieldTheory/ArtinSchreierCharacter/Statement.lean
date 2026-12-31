import AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.GaloisCharacter

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def RayClassCharLiftsToIdeles : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (l : ℕ) [Fact l.Prime] (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (m : B.HDiv ka K), 0 ≤ m → ∀ (h : B.HDiv ka K → (EllAdicAlgClosure l)ˣ) (n : ℕ), 0 < n →
    (∀ D D', h (D + D') = h D * h D') → (∀ D, h D ^ n = 1) →
    (∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1) →
    ∃ ch : Ide ka K →* (EllAdicAlgClosure l)ˣ, (∀ x, ch x ^ n = 1) ∧
      (∀ x : Ide ka K, (∃ a : Kˣ, ∀ v, (x : B.HPlace ka K → Kˣ) v = a) → ch x = 1) ∧
      (∀ x ∈ UnitIdelesOneModDivisor m, ch x = 1) ∧ ∀ D : B.HDiv ka K, (∀ v ∈ m.support, D v = 0) → ch (piE pi D) = h D

def UnramifiedCharFrobeniusValue : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (R : Type) [CommMonoid R] (η : HE.GK K →* Rˣ) (x : B.HPlace ka K),
    (∀ w : ValuationSubring (HE.Cl K), HE.below w = x.1 → ∀ i, HE.InertAt i w → η i = 1) →
    ∀ g g', IsFrobeniusOverPlace x g → IsFrobeniusOverPlace x g' → η g = η g'

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
