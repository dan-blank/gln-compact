import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace Y

open B

def IsNonHyperelliptic (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ P Q : HPlace k F,
    Module.finrank k (LSp (Finsupp.single P (1 : ℤ) + Finsupp.single Q 1)) ≤ 1

end Y
end PadicSections
