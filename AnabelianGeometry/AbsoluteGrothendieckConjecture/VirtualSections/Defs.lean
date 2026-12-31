import AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.Defs

namespace AbsoluteGrothendieck.VirtualSectionRetraction
open AbsoluteGrothendieck.LocalPointsOfSections MeasureTheory Pointwise
noncomputable section

class Pf (P : Type) [Group P] [TopologicalSpace P] : Prop extends IsTopologicalGroup P, CompactSpace P,
  T2Space P, TotallyDisconnectedSpace P

end
end AbsoluteGrothendieck.VirtualSectionRetraction
