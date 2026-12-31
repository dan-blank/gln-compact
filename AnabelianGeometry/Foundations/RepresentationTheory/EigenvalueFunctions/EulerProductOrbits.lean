import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR PowerSeries

abbrev Orb {X : Type} (ph : Equiv.Perm X) : Type :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers ph) X)

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
