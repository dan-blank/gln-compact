import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

section
variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
def placeOrder₅ (V : HPlace k F) (f : F) : ℤ := if h : f ≠ 0 ∧ ∃ D, IsDivOf k F f D then h.2.choose V else 0
def ht (f : F) : ℤ := ∑ᶠ V : HPlace k F, max (-placeOrder₅ k V f) 0
end
end

end Sa
end G
end PadicSections
