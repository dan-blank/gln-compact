import AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

abbrev WittDigitGaloisAction {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (g : HE.GK K) :
    RamifiedWittVector p E (HE.Cl K) →+* RamifiedWittVector p E (HE.Cl K) :=
  wm p E (g : HE.Cl K →+* HE.Cl K)

end AffineCurveCorrespondences
end G
end PadicSections
