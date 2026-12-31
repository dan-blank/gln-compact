import Mathlib
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements

namespace PadicSections
namespace G

open B

structure KummerCover (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ) (h : F) : Type 1 where
  E : Type
  [fE : Field E]
  [aFE : Algebra F E]
  [akE : Algebra k E]
  [tow : IsScalarTower k F E]
  y : E
  pow : y ^ n = algebraMap F E h
  gen : IntermediateField.adjoin F ({y} : Set E) = ⊤
  ff : IsFunField k E

attribute [instance] KummerCover.fE KummerCover.aFE KummerCover.akE KummerCover.tow

noncomputable def FunctionFieldElementDegree (k E : Type) [Field k] [Field E] [Algebra k E] (z : E) : ℕ :=
  Module.finrank (IntermediateField.adjoin k ({z} : Set E)) E

def DegreeEqPoleDegree : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E], IsFunField k E →
    ∀ (z : E) (Z P : HDiv k E) (m : ℕ), 0 ≤ Z → 0 ≤ P → (∀ V, Z V = 0 ∨ P V = 0) →
      P.deg = m → 1 ≤ m → IsDivOf k E z (Z - P) → FunctionFieldElementDegree k E z = m

end G
end PadicSections
