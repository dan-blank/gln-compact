import AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part11

namespace ProPGrothendieck.Birational₂
open IntermediateField
open scoped Pointwise

example : OfC → ExistsCorrespondingValuation → ValuationIndependenceStatement → ResidueFieldValueGroupDimension → TameInertiaConjugation → DecompositionGroupOpenImage → NormalSubgroupsOfOpenImage → InertiaMapsToGeometricGroup := fun h a b c d e => (h.2.2.1 a b c d e).1

end ProPGrothendieck.Birational₂
