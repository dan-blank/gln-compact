import Mathlib
import AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

example : IsTopologicalGroup (GK K) := inferInstance
example : IsTopologicalGroup (RatFuncZModGaloisGroup p) := inferInstance

end HE
end G
end PadicSections

end
