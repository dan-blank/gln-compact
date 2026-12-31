import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LevelEdgesTheorem
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExtensionByZero

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
theorem map_procyclic_closure {P G : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {t : P →* G} (c : Continuous t) (y : P) : (Cyc y).map t = Cyc (t y) :=
  SetLike.coe_injective ((c.isClosedMap.closure_image_eq_of_continuous c _).symm.trans (congrArg closure (by rw [← Subgroup.coe_map, MonoidHom.map_zpowers])))
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
