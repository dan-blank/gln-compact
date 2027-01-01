import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus

noncomputable section

namespace PadicSections
namespace G

open B

def twistedField (Ω : Type) : Type := Ω

instance twistedField.instField (Ω : Type) [Field Ω] : Field (twistedField Ω) := inferInstanceAs (Field Ω)

instance twistedField.instAlgClosed (Ω : Type) [Field Ω] [IsAlgClosed Ω] : IsAlgClosed (twistedField Ω) :=
  inferInstanceAs (IsAlgClosed Ω)

end G
end PadicSections
