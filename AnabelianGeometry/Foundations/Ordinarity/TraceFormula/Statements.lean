import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Defs
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def RiemannRochForForms (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ E : HDiv k F, FiniteDimensional k (BoundedPoleForms k F E) ∧
      (Module.finrank k (BoundedPoleForms k F E) : ℤ) = E.deg + g - 1 + Module.finrank k (LSp (-E))

def MovingLemma (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (M : HDiv k F) (T : Set (HPlace k F)), T.Finite → ∃ D : HDiv k F, D - M ∈ Prin k F ∧ ∀ V ∈ T, D V = 0

def PlacesDegreeOne (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ V : HPlace k F, V.deg = 1

end O
end PadicSections
