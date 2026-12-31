import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions

noncomputable section

namespace PadicSections
namespace G

variable (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']

def ConstantFieldCompositum₂ : IntermediateField K' (HE.Cl K') :=
  IntermediateField.adjoin K' (HE.kSet (K := K') p)

end G
end PadicSections
