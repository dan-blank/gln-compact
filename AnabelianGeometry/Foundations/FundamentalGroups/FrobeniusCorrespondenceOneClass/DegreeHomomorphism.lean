import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

instance absoluteGalois_t2Space (E : Type) [Field E] : T2Space (GK E) := inferInstance
instance totallyDisconnectedSpace_GK (E : Type) [Field E] : TotallyDisconnectedSpace (GK E) := inferInstance

end G
end PadicSections

end
