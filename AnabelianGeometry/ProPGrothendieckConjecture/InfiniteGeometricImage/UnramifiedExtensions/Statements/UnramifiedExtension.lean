import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements

namespace ProPGrothendieck.SO.W
open IntermediateField MulAut AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (j : Q →* E) (κ : E →* MulAut Q) (Γ : Subgroup E)
def HasInfiniteOuterImage : Prop := (conj : Q →* _).range.relIndex (Γ.map κ) = 0
end
end ProPGrothendieck.SO.W
