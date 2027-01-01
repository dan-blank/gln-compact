import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

variable (ka) in
def dvF (a : K) : B.HDiv ka K :=
  if h : ∃ D : B.HDiv ka K, B.IsDivOf ka K a D then h.choose else 0

end FunctionFieldLFunctionRoots
end G
end PadicSections
