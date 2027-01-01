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

end G
end PadicSections
