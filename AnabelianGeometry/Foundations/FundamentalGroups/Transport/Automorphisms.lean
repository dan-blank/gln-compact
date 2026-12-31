import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleAutomorphismTransport

variable {F E F' E' : Type} [Field F] [Field E] [Algebra F E] [Field F'] [Field E'] [Algebra F' E']

def Compat (tF : F ≃+* F') (tE : E ≃+* E') : Prop :=
  ∀ x, tE (algebraMap F E x) = algebraMap F' E' (tF x)

end CompatibleAutomorphismTransport
end G
end PadicSections
