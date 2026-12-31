import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

def HasValueAtPlace {κ F : Type} [Field κ] [Field F] [Algebra κ F] (x : HPlace κ F) (f : F) (c : κ) : Prop :=
  x.1.valuation (f - algebraMap κ F c) < 1

end G
end PadicSections
