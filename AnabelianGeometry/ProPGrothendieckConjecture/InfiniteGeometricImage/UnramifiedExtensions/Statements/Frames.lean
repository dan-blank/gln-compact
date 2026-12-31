import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements

namespace ProPGrothendieck.SO.W
open MulAut
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
abbrev Fr := ∀ (Q E : Type) [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop
variable (𝒜 : Fr)
end ProPGrothendieck.SO.W
