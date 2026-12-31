import AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualSections.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.ClassFunctions.BesselInequality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Decomposition.TraceSplitting
import ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.VirtualSectionRetraction
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.LocalPointsOfSections Pointwise
open scoped Kronecker
noncomputable section

instance instProfiniteGG (k : Type) [Field k] [NumberField k] : Pf (GG k) := {}
instance instProfinitePP (k : Type) [Field k] [NumberField k] : Pf (PP k) := {}

variable {P G : Type} [Group P] [TopologicalSpace P] [Group G] [TopologicalSpace G]

end
end AbsoluteGrothendieck.VirtualSectionRetraction
