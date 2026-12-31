import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace PadicSections
namespace B

section
variable (k : Type) [Field k] [CharZero k] (F : Type) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def Bridge_place : HPlace k F ≃ AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F := Equiv.refl _

end

def PlaceDegreeOneOfAlgClosed : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (V : HPlace k F), V.deg = 1

section Glue
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

omit [CharZero k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] in
theorem Bridge_isUnif_iff (V : HPlace k F) (t : F) :
    IsUnif V t ↔ AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsUnif (Bridge_place k F V) t := by
  constructor
  · intro ht
    exact ⟨fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero]), ht.1, ht.2⟩
  · intro ht
    exact ⟨ht.2.1, ht.2.2⟩

end Glue

end B
end PadicSections
